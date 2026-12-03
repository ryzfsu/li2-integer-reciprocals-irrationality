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
def q11EdgeS004G024082F02U : Rat := ((26618567944433760397949 : Rat) / 5887976825446319005000)
def q11EdgeS004G024082F02LogArgument : Rat := ((731831355764051755855234517576540874843406601 : Rat) / 34668271096992912541193318904224190025000000)
def q11EdgeS004G024082F02AtanArgument : Rat := ((26618567944433760397949 : Rat) / 4825266453950000000000)
theorem q11EdgeS004G024082F02U_exact : q11EdgeS004G024082X + frequencyEdge 2 = q11EdgeS004G024082F02U := by
  have hBridge1 : q11EdgeS004G024082X = N3.frac (11898625880817962885449) (5887976825446319005000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11898625880817962885449 : Int) * 2 + (5 : Int) * 5887976825446319005000) * (5887976825446319005000 : Int) = (26618567944433760397949 : Int) * 5887976825446319005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G024082X + frequencyEdge 2) = N3.frac (26618567944433760397949) (5887976825446319005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G024082F02U = N3.frac (26618567944433760397949) (5887976825446319005000) := rfl
  have hInt9 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26618567944433760397949 : Int) * 5887976825446319005000 = (26618567944433760397949 : Int) * 5887976825446319005000 := rfl
  have hBridge12 : (q11EdgeS004G024082X + frequencyEdge 2) = q11EdgeS004G024082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G024082F02LogArgument_exact : q11EdgeS004G024082F02U ^ 2 + q11EdgeS004G024082Y ^ 2 = q11EdgeS004G024082F02LogArgument := by
  have hBridge1 : q11EdgeS004G024082F02U = N3.frac (26618567944433760397949) (5887976825446319005000) := rfl
  have hInt2 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26618567944433760397949 : Int) * (26618567944433760397949 : Int) * (34668271096992912541193318904224190025000000 : Int) = (708548159412436548384632017576540874843406601 : Int) * 5887976825446319005000 * 5887976825446319005000 := rfl
  have hBridge6 : (q11EdgeS004G024082F02U * q11EdgeS004G024082F02U) = N3.frac (708548159412436548384632017576540874843406601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F02U ^ 2) = (q11EdgeS004G024082F02U * q11EdgeS004G024082F02U) := pow_two q11EdgeS004G024082F02U
  have hBridge8 : (q11EdgeS004G024082F02U ^ 2) = N3.frac (708548159412436548384632017576540874843406601) (34668271096992912541193318904224190025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((708548159412436548384632017576540874843406601 : Int) * 1386730843879716501647732756168967601 + (931327854064608298824100000000000000 : Int) * 34668271096992912541193318904224190025000000) * (34668271096992912541193318904224190025000000 : Int) = (731831355764051755855234517576540874843406601 : Int) * 34668271096992912541193318904224190025000000 * 1386730843879716501647732756168967601 := rfl
  have hBridge21 : ((q11EdgeS004G024082F02U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = N3.frac (731831355764051755855234517576540874843406601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G024082F02LogArgument = N3.frac (731831355764051755855234517576540874843406601) (34668271096992912541193318904224190025000000) := rfl
  have hInt23 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (731831355764051755855234517576540874843406601 : Int) * 34668271096992912541193318904224190025000000 = (731831355764051755855234517576540874843406601 : Int) * 34668271096992912541193318904224190025000000 := rfl
  have hBridge26 : ((q11EdgeS004G024082F02U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = q11EdgeS004G024082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G024082F02AtanArgument_exact : q11EdgeS004G024082F02U / q11EdgeS004G024082Y = q11EdgeS004G024082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G024082F02U = N3.frac (26618567944433760397949) (5887976825446319005000) := rfl
  have hBridge2 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965053290790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26618567944433760397949 : Int) * 1177595365089263801 * (4825266453950000000000 : Int) = (26618567944433760397949 : Int) * 5887976825446319005000 * (965053290790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G024082F02U / q11EdgeS004G024082Y) = N3.frac (26618567944433760397949) (4825266453950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G024082F02AtanArgument = N3.frac (26618567944433760397949) (4825266453950000000000) := rfl
  have hInt10 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26618567944433760397949 : Int) * 4825266453950000000000 = (26618567944433760397949 : Int) * 4825266453950000000000 := rfl
  have hBridge13 : (q11EdgeS004G024082F02U / q11EdgeS004G024082Y) = q11EdgeS004G024082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G024082F02LogK : Int := 4
def q11EdgeS004G024082F02LogDown : Rat := ((725318370887 : Rat) / 549755813888)
def q11EdgeS004G024082F02LogUp : Rat := ((1450636741775 : Rat) / 1099511627776)
def q11EdgeS004G024082F02LogY : Rat := ((175562556999 : Rat) / 1275074184775)
theorem q11EdgeS004G024082F02LogK_exact : logRed q11EdgeS004G024082F02LogArgument = q11EdgeS004G024082F02LogK := by
  have hBridge1 : q11EdgeS004G024082F02LogArgument = N3.frac (731831355764051755855234517576540874843406601) (34668271096992912541193318904224190025000000) := rfl
  have hInt2 : (34668271096992912541193318904224190025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8702440952095213707507247924535662459153401 : Int) * 731831355764051755855234517576540874843406601 + (-183704550556051849852912659451606619030650211 : Int) * 34668271096992912541193318904224190025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G024082F02LogArgument.num = (731831355764051755855234517576540874843406601 : Int) ∧ q11EdgeS004G024082F02LogArgument.den = (34668271096992912541193318904224190025000000 : Nat) := N3.canonical hInt2 (8702440952095213707507247924535662459153401) (-183704550556051849852912659451606619030650211) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 731831355764051755855234517576540874843406601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (731831355764051755855234517576540874843406601 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 731831355764051755855234517576540874843406601 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (731831355764051755855234517576540874843406601 : Int) * 1 * (1109384675103773201318186204935174080800000000 : Int) = (731831355764051755855234517576540874843406601 : Int) * 34668271096992912541193318904224190025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G024082F02LogArgument / pow2z (5 : Int)) = N3.frac (731831355764051755855234517576540874843406601) (1109384675103773201318186204935174080800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (731831355764051755855234517576540874843406601 : Int) * 3 ≤ (4 : Int) * 1109384675103773201318186204935174080800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2242044633122937537707041267011073698669780197 rfl
  have hBridge42 : (q11EdgeS004G024082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (1109384675103773201318186204935174080800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1109384675103773201318186204935174080799999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (731831355764051755855234517576540874843406601 : Int) * 3 < (2 : Int) * 1109384675103773201318186204935174080800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23275282915391135070668857140725537069780196 rfl
  have hBridge46 : (q11EdgeS004G024082F02LogArgument / pow2z (5 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G024082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G024082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 731831355764051755855234517576540874843406601 : Int) - (Nat.log2 34668271096992912541193318904224190025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G024082F02LogArgument 5 he hBridge42 hBridge46
theorem q11EdgeS004G024082F02LogDown_exact : rdn (q11EdgeS004G024082F02LogArgument / pow2z q11EdgeS004G024082F02LogK) = q11EdgeS004G024082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G024082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G024082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F02LogArgument = N3.frac (731831355764051755855234517576540874843406601) (34668271096992912541193318904224190025000000) := rfl
  have hInt10 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (554692337551886600659093102467587040400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (731831355764051755855234517576540874843406601 : Int) * 1 * (554692337551886600659093102467587040400000000 : Int) = (731831355764051755855234517576540874843406601 : Int) * 34668271096992912541193318904224190025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F02LogArgument / pow2z q11EdgeS004G024082F02LogK) = N3.frac (731831355764051755855234517576540874843406601) (554692337551886600659093102467587040400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (554692337551886600659093102467587040400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1450636741774 : Int) * 554692337551886600659093102467587040400000000 ≤ (731831355764051755855234517576540874843406601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 376940218664344341506956240869375296933349376 rfl
  have hInt18 : (731831355764051755855234517576540874843406601 : Int) * 1099511627776 < ((1450636741774 : Int)+1) * 554692337551886600659093102467587040400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177752118887542259152136861598211743466650623 rfl
  have hBridge19 : (rdn (q11EdgeS004G024082F02LogArgument / pow2z q11EdgeS004G024082F02LogK)) = N3.frac (1450636741774) 1099511627776 := root129_rdn_cert (1450636741774 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082F02LogDown = N3.frac (725318370887) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1450636741774 : Int) * 549755813888 = (725318370887 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G024082F02LogArgument / pow2z q11EdgeS004G024082F02LogK)) = q11EdgeS004G024082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082F02LogUp_exact : rup (q11EdgeS004G024082F02LogArgument / pow2z q11EdgeS004G024082F02LogK) = q11EdgeS004G024082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G024082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G024082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F02LogArgument = N3.frac (731831355764051755855234517576540874843406601) (34668271096992912541193318904224190025000000) := rfl
  have hInt10 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (554692337551886600659093102467587040400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (731831355764051755855234517576540874843406601 : Int) * 1 * (554692337551886600659093102467587040400000000 : Int) = (731831355764051755855234517576540874843406601 : Int) * 34668271096992912541193318904224190025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F02LogArgument / pow2z q11EdgeS004G024082F02LogK) = N3.frac (731831355764051755855234517576540874843406601) (554692337551886600659093102467587040400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (554692337551886600659093102467587040400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1450636741775 : Int)-1) * 554692337551886600659093102467587040400000000 < (731831355764051755855234517576540874843406601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376940218664344341506956240869375296933349375 rfl
  have hInt18 : (731831355764051755855234517576540874843406601 : Int) * 1099511627776 ≤ (1450636741775 : Int) * 554692337551886600659093102467587040400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177752118887542259152136861598211743466650624 rfl
  have hBridge19 : (rup (q11EdgeS004G024082F02LogArgument / pow2z q11EdgeS004G024082F02LogK)) = N3.frac (1450636741775) 1099511627776 := root129_rup_cert (1450636741775 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082F02LogUp = N3.frac (1450636741775) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1450636741775 : Int) * 1099511627776 = (1450636741775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G024082F02LogArgument / pow2z q11EdgeS004G024082F02LogK)) = q11EdgeS004G024082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082F02LogY_exact : logCoordinate q11EdgeS004G024082F02LogDown = q11EdgeS004G024082F02LogY := by
  have hBridge1 : q11EdgeS004G024082F02LogDown = N3.frac (725318370887) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((725318370887 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (175562556999 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G024082F02LogDown - (1 : Rat)) = N3.frac (175562556999) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((725318370887 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1275074184775 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G024082F02LogDown + (1 : Rat)) = N3.frac (1275074184775) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175562556999 : Int) * 549755813888 * (1275074184775 : Int) = (175562556999 : Int) * 549755813888 * (1275074184775 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G024082F02LogDown - (1 : Rat)) / (q11EdgeS004G024082F02LogDown + (1 : Rat))) = N3.frac (175562556999) (1275074184775) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G024082F02LogDown = ((q11EdgeS004G024082F02LogDown - (1 : Rat)) / (q11EdgeS004G024082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G024082F02LogDown = N3.frac (175562556999) (1275074184775) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G024082F02LogY = N3.frac (175562556999) (1275074184775) := rfl
  have hInt23 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175562556999 : Int) * 1275074184775 = (175562556999 : Int) * 1275074184775 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G024082F02LogDown = q11EdgeS004G024082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G024082F02LogH0 : Rat := ((880263149975323079740527305897940595172231400861079001029439893122196203111092217243069182920758683190818417931642307943132 : Rat) / 874672064258270171772427026762556317751539451941737121549410369279793065786944164176815177538410383518092811298370361328125)
def q11EdgeS004G024082F02LogH1 : Rat := ((544193825763588356211735367390528858157847461823356225835353367819467128835231140284317813484239021 : Rat) / 1613970544981830909555229417516639414710816881518132170759358551755908768134772832257652435302734375)
def q11EdgeS004G024082F02LogH2 : Rat := ((67090623040620595758511880260228332512017834934256821959966337758123601632 : Rat) / 330905087049577429885482232268830775996866005461445855645286015565673828125)
def q11EdgeS004G024082F02LogH3 : Rat := ((29511368224347522122991883315019661081169397634007 : Rat) / 203531923756119873572691653808390214766003280078125)
def q11EdgeS004G024082F02LogH4 : Rat := ((18161355846256183374780884 : Rat) / 160955603491283453338261875)
def q11EdgeS004G024082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082F02LogP1 : Rat := ((30822211420027123886001 : Rat) / 1625814176679630841800625)
def q11EdgeS004G024082F02LogP2 : Rat := ((950008716820850452697710336368031795243772001 : Rat) / 2643271737092465890554437062446626165792250390625)
def q11EdgeS004G024082F02LogP3 : Rat := ((29281369520720930845386542376273632860363056911893386865760359658001 : Rat) / 4297468662981525063447821198296503584374883187810985138250467734619140625)
def q11EdgeS004G024082F02LogP4 : Rat := ((902516562035598825864536531279879972925763079760756897583467035760558391256968378471544001 : Rat) / 6986885476111822119286707435136967163250289530381524548741811912363241420496852087695465087890625)
def q11EdgeS004G024082F02LogP5 : Rat := ((27817556285137252333443177274478422856884881044226973480752273513256159624837669685641063618049215402105579430001 : Rat) / 11359377457899612620421130217695536594175837038204378201940394406231078776453820313984612695304030954780426120758056640625)
def q11EdgeS004G024082F02LogP6 : Rat := ((857398601009004715364778410393444003503270392775018565341903933139108699408509670066928956949866866804998837877668117923245397683316001 : Rat) / 18468236909308216647232537993893273304985432891367020479845904148660788986638408056500272708949448432277517602114380110499306755125522613525390625)
theorem q11EdgeS004G024082F02LogH6_exact : hsum (q11EdgeS004G024082F02LogY ^ 2) 6 0 = q11EdgeS004G024082F02LogH6 := by
  have hBridge1 : q11EdgeS004G024082F02LogY = N3.frac (175562556999) (1275074184775) := rfl
  have hInt2 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175562556999 : Int) * (175562556999 : Int) * (1625814176679630841800625 : Int) = (30822211420027123886001 : Int) * 1275074184775 * 1275074184775 := rfl
  have hBridge6 : (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) = N3.frac (30822211420027123886001) (1625814176679630841800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F02LogY ^ 2) = (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) := pow_two q11EdgeS004G024082F02LogY
  have hBridge8 : (q11EdgeS004G024082F02LogY ^ 2) = N3.frac (30822211420027123886001) (1625814176679630841800625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G024082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G024082F02LogH5_exact : hsum (q11EdgeS004G024082F02LogY ^ 2) 5 1 = q11EdgeS004G024082F02LogH5 := by
  have hBridge1 : q11EdgeS004G024082F02LogY = N3.frac (175562556999) (1275074184775) := rfl
  have hInt2 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175562556999 : Int) * (175562556999 : Int) * (1625814176679630841800625 : Int) = (30822211420027123886001 : Int) * 1275074184775 * 1275074184775 := rfl
  have hBridge6 : (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) = N3.frac (30822211420027123886001) (1625814176679630841800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F02LogY ^ 2) = (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) := pow_two q11EdgeS004G024082F02LogY
  have hBridge8 : (q11EdgeS004G024082F02LogY ^ 2) = N3.frac (30822211420027123886001) (1625814176679630841800625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30822211420027123886001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1625814176679630841800625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G024082F02LogY ^ 2) * q11EdgeS004G024082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082F02LogY ^ 2) * q11EdgeS004G024082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082F02LogY ^ 2) * q11EdgeS004G024082F02LogH6)) = q11EdgeS004G024082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F02LogY ^ 2) 5 0 q11EdgeS004G024082F02LogH6 q11EdgeS004G024082F02LogH5 q11EdgeS004G024082F02LogH6_exact hBridge32
theorem q11EdgeS004G024082F02LogH4_exact : hsum (q11EdgeS004G024082F02LogY ^ 2) 4 2 = q11EdgeS004G024082F02LogH4 := by
  have hBridge1 : q11EdgeS004G024082F02LogY = N3.frac (175562556999) (1275074184775) := rfl
  have hInt2 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175562556999 : Int) * (175562556999 : Int) * (1625814176679630841800625 : Int) = (30822211420027123886001 : Int) * 1275074184775 * 1275074184775 := rfl
  have hBridge6 : (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) = N3.frac (30822211420027123886001) (1625814176679630841800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F02LogY ^ 2) = (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) := pow_two q11EdgeS004G024082F02LogY
  have hBridge8 : (q11EdgeS004G024082F02LogY ^ 2) = N3.frac (30822211420027123886001) (1625814176679630841800625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F02LogH4 = N3.frac (18161355846256183374780884) (160955603491283453338261875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17883955943475939259806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30822211420027123886001 : Int) * (1 : Int) * (17883955943475939259806875 : Int) = (30822211420027123886001 : Int) * 1625814176679630841800625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G024082F02LogY ^ 2) * q11EdgeS004G024082F02LogH5) = N3.frac (30822211420027123886001) (17883955943475939259806875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17883955943475939259806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (160955603491283453338261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17883955943475939259806875 + (30822211420027123886001 : Int) * 9) * (160955603491283453338261875 : Int) = (18161355846256183374780884 : Int) * 9 * 17883955943475939259806875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082F02LogY ^ 2) * q11EdgeS004G024082F02LogH5)) = N3.frac (18161355846256183374780884) (160955603491283453338261875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (160955603491283453338261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (160955603491283453338261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18161355846256183374780884 : Int) * 160955603491283453338261875 = (18161355846256183374780884 : Int) * 160955603491283453338261875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082F02LogY ^ 2) * q11EdgeS004G024082F02LogH5)) = q11EdgeS004G024082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F02LogY ^ 2) 4 1 q11EdgeS004G024082F02LogH5 q11EdgeS004G024082F02LogH4 q11EdgeS004G024082F02LogH5_exact hBridge32
theorem q11EdgeS004G024082F02LogH3_exact : hsum (q11EdgeS004G024082F02LogY ^ 2) 3 3 = q11EdgeS004G024082F02LogH3 := by
  have hBridge1 : q11EdgeS004G024082F02LogY = N3.frac (175562556999) (1275074184775) := rfl
  have hInt2 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175562556999 : Int) * (175562556999 : Int) * (1625814176679630841800625 : Int) = (30822211420027123886001 : Int) * 1275074184775 * 1275074184775 := rfl
  have hBridge6 : (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) = N3.frac (30822211420027123886001) (1625814176679630841800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F02LogY ^ 2) = (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) := pow_two q11EdgeS004G024082F02LogY
  have hBridge8 : (q11EdgeS004G024082F02LogY ^ 2) = N3.frac (30822211420027123886001) (1625814176679630841800625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F02LogH3 = N3.frac (29511368224347522122991883315019661081169397634007) (203531923756119873572691653808390214766003280078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F02LogH4 = N3.frac (18161355846256183374780884) (160955603491283453338261875) := rfl
  have hInt19 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (160955603491283453338261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29075989108017124796098807686912887823714754296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30822211420027123886001 : Int) * (18161355846256183374780884 : Int) * (29075989108017124796098807686912887823714754296875 : Int) = (62197016618628189556153661158110465350663333876 : Int) * 1625814176679630841800625 * 160955603491283453338261875 := rfl
  have hBridge23 : ((q11EdgeS004G024082F02LogY ^ 2) * q11EdgeS004G024082F02LogH4) = N3.frac (62197016618628189556153661158110465350663333876) (29075989108017124796098807686912887823714754296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29075989108017124796098807686912887823714754296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (203531923756119873572691653808390214766003280078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29075989108017124796098807686912887823714754296875 + (62197016618628189556153661158110465350663333876 : Int) * 7) * (203531923756119873572691653808390214766003280078125 : Int) = (29511368224347522122991883315019661081169397634007 : Int) * 7 * 29075989108017124796098807686912887823714754296875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082F02LogY ^ 2) * q11EdgeS004G024082F02LogH4)) = N3.frac (29511368224347522122991883315019661081169397634007) (203531923756119873572691653808390214766003280078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (203531923756119873572691653808390214766003280078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (203531923756119873572691653808390214766003280078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29511368224347522122991883315019661081169397634007 : Int) * 203531923756119873572691653808390214766003280078125 = (29511368224347522122991883315019661081169397634007 : Int) * 203531923756119873572691653808390214766003280078125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082F02LogY ^ 2) * q11EdgeS004G024082F02LogH4)) = q11EdgeS004G024082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F02LogY ^ 2) 3 2 q11EdgeS004G024082F02LogH4 q11EdgeS004G024082F02LogH3 q11EdgeS004G024082F02LogH4_exact hBridge32
theorem q11EdgeS004G024082F02LogH2_exact : hsum (q11EdgeS004G024082F02LogY ^ 2) 2 4 = q11EdgeS004G024082F02LogH2 := by
  have hBridge1 : q11EdgeS004G024082F02LogY = N3.frac (175562556999) (1275074184775) := rfl
  have hInt2 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175562556999 : Int) * (175562556999 : Int) * (1625814176679630841800625 : Int) = (30822211420027123886001 : Int) * 1275074184775 * 1275074184775 := rfl
  have hBridge6 : (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) = N3.frac (30822211420027123886001) (1625814176679630841800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F02LogY ^ 2) = (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) := pow_two q11EdgeS004G024082F02LogY
  have hBridge8 : (q11EdgeS004G024082F02LogY ^ 2) = N3.frac (30822211420027123886001) (1625814176679630841800625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F02LogH2 = N3.frac (67090623040620595758511880260228332512017834934256821959966337758123601632) (330905087049577429885482232268830775996866005461445855645286015565673828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F02LogH3 = N3.frac (29511368224347522122991883315019661081169397634007) (203531923756119873572691653808390214766003280078125) := rfl
  have hInt19 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (203531923756119873572691653808390214766003280078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (330905087049577429885482232268830775996866005461445855645286015565673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30822211420027123886001 : Int) * (29511368224347522122991883315019661081169397634007 : Int) * (330905087049577429885482232268830775996866005461445855645286015565673828125 : Int) = (909605630705109781415433806462177312644633841967650830909134644988836007 : Int) * 1625814176679630841800625 * 203531923756119873572691653808390214766003280078125 := rfl
  have hBridge23 : ((q11EdgeS004G024082F02LogY ^ 2) * q11EdgeS004G024082F02LogH3) = N3.frac (909605630705109781415433806462177312644633841967650830909134644988836007) (330905087049577429885482232268830775996866005461445855645286015565673828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (330905087049577429885482232268830775996866005461445855645286015565673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (330905087049577429885482232268830775996866005461445855645286015565673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 330905087049577429885482232268830775996866005461445855645286015565673828125 + (909605630705109781415433806462177312644633841967650830909134644988836007 : Int) * 5) * (330905087049577429885482232268830775996866005461445855645286015565673828125 : Int) = (67090623040620595758511880260228332512017834934256821959966337758123601632 : Int) * 5 * 330905087049577429885482232268830775996866005461445855645286015565673828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082F02LogY ^ 2) * q11EdgeS004G024082F02LogH3)) = N3.frac (67090623040620595758511880260228332512017834934256821959966337758123601632) (330905087049577429885482232268830775996866005461445855645286015565673828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (330905087049577429885482232268830775996866005461445855645286015565673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (330905087049577429885482232268830775996866005461445855645286015565673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67090623040620595758511880260228332512017834934256821959966337758123601632 : Int) * 330905087049577429885482232268830775996866005461445855645286015565673828125 = (67090623040620595758511880260228332512017834934256821959966337758123601632 : Int) * 330905087049577429885482232268830775996866005461445855645286015565673828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082F02LogY ^ 2) * q11EdgeS004G024082F02LogH3)) = q11EdgeS004G024082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F02LogY ^ 2) 2 3 q11EdgeS004G024082F02LogH3 q11EdgeS004G024082F02LogH2 q11EdgeS004G024082F02LogH3_exact hBridge32
theorem q11EdgeS004G024082F02LogH1_exact : hsum (q11EdgeS004G024082F02LogY ^ 2) 1 5 = q11EdgeS004G024082F02LogH1 := by
  have hBridge1 : q11EdgeS004G024082F02LogY = N3.frac (175562556999) (1275074184775) := rfl
  have hInt2 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175562556999 : Int) * (175562556999 : Int) * (1625814176679630841800625 : Int) = (30822211420027123886001 : Int) * 1275074184775 * 1275074184775 := rfl
  have hBridge6 : (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) = N3.frac (30822211420027123886001) (1625814176679630841800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F02LogY ^ 2) = (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) := pow_two q11EdgeS004G024082F02LogY
  have hBridge8 : (q11EdgeS004G024082F02LogY ^ 2) = N3.frac (30822211420027123886001) (1625814176679630841800625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F02LogH1 = N3.frac (544193825763588356211735367390528858157847461823356225835353367819467128835231140284317813484239021) (1613970544981830909555229417516639414710816881518132170759358551755908768134772832257652435302734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F02LogH2 = N3.frac (67090623040620595758511880260228332512017834934256821959966337758123601632) (330905087049577429885482232268830775996866005461445855645286015565673828125) := rfl
  have hInt19 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (330905087049577429885482232268830775996866005461445855645286015565673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (537990181660610303185076472505546471570272293839377390253119517251969589378257610752550811767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30822211420027123886001 : Int) * (67090623040620595758511880260228332512017834934256821959966337758123601632 : Int) * (537990181660610303185076472505546471570272293839377390253119517251969589378257610752550811767578125 : Int) = (2067881367659351008886298294994128862525055994659611860744616855832513152324509843922333905553632 : Int) * 1625814176679630841800625 * 330905087049577429885482232268830775996866005461445855645286015565673828125 := rfl
  have hBridge23 : ((q11EdgeS004G024082F02LogY ^ 2) * q11EdgeS004G024082F02LogH2) = N3.frac (2067881367659351008886298294994128862525055994659611860744616855832513152324509843922333905553632) (537990181660610303185076472505546471570272293839377390253119517251969589378257610752550811767578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (537990181660610303185076472505546471570272293839377390253119517251969589378257610752550811767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1613970544981830909555229417516639414710816881518132170759358551755908768134772832257652435302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 537990181660610303185076472505546471570272293839377390253119517251969589378257610752550811767578125 + (2067881367659351008886298294994128862525055994659611860744616855832513152324509843922333905553632 : Int) * 3) * (1613970544981830909555229417516639414710816881518132170759358551755908768134772832257652435302734375 : Int) = (544193825763588356211735367390528858157847461823356225835353367819467128835231140284317813484239021 : Int) * 3 * 537990181660610303185076472505546471570272293839377390253119517251969589378257610752550811767578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082F02LogY ^ 2) * q11EdgeS004G024082F02LogH2)) = N3.frac (544193825763588356211735367390528858157847461823356225835353367819467128835231140284317813484239021) (1613970544981830909555229417516639414710816881518132170759358551755908768134772832257652435302734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1613970544981830909555229417516639414710816881518132170759358551755908768134772832257652435302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1613970544981830909555229417516639414710816881518132170759358551755908768134772832257652435302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (544193825763588356211735367390528858157847461823356225835353367819467128835231140284317813484239021 : Int) * 1613970544981830909555229417516639414710816881518132170759358551755908768134772832257652435302734375 = (544193825763588356211735367390528858157847461823356225835353367819467128835231140284317813484239021 : Int) * 1613970544981830909555229417516639414710816881518132170759358551755908768134772832257652435302734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082F02LogY ^ 2) * q11EdgeS004G024082F02LogH2)) = q11EdgeS004G024082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F02LogY ^ 2) 1 4 q11EdgeS004G024082F02LogH2 q11EdgeS004G024082F02LogH1 q11EdgeS004G024082F02LogH2_exact hBridge32
theorem q11EdgeS004G024082F02LogH0_exact : hsum (q11EdgeS004G024082F02LogY ^ 2) 0 6 = q11EdgeS004G024082F02LogH0 := by
  have hBridge1 : q11EdgeS004G024082F02LogY = N3.frac (175562556999) (1275074184775) := rfl
  have hInt2 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175562556999 : Int) * (175562556999 : Int) * (1625814176679630841800625 : Int) = (30822211420027123886001 : Int) * 1275074184775 * 1275074184775 := rfl
  have hBridge6 : (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) = N3.frac (30822211420027123886001) (1625814176679630841800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F02LogY ^ 2) = (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) := pow_two q11EdgeS004G024082F02LogY
  have hBridge8 : (q11EdgeS004G024082F02LogY ^ 2) = N3.frac (30822211420027123886001) (1625814176679630841800625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F02LogH0 = N3.frac (880263149975323079740527305897940595172231400861079001029439893122196203111092217243069182920758683190818417931642307943132) (874672064258270171772427026762556317751539451941737121549410369279793065786944164176815177538410383518092811298370361328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F02LogH1 = N3.frac (544193825763588356211735367390528858157847461823356225835353367819467128835231140284317813484239021) (1613970544981830909555229417516639414710816881518132170759358551755908768134772832257652435302734375) := rfl
  have hInt19 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1613970544981830909555229417516639414710816881518132170759358551755908768134772832257652435302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (874672064258270171772427026762556317751539451941737121549410369279793065786944164176815177538410383518092811298370361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30822211420027123886001 : Int) * (544193825763588356211735367390528858157847461823356225835353367819467128835231140284317813484239021 : Int) * (874672064258270171772427026762556317751539451941737121549410369279793065786944164176815177538410383518092811298370361328125 : Int) = (5591085717052907968100279135384277420691948919341879480029523842403137324148053066254005382348299672725606633271946615007 : Int) * 1625814176679630841800625 * 1613970544981830909555229417516639414710816881518132170759358551755908768134772832257652435302734375 := rfl
  have hBridge23 : ((q11EdgeS004G024082F02LogY ^ 2) * q11EdgeS004G024082F02LogH1) = N3.frac (5591085717052907968100279135384277420691948919341879480029523842403137324148053066254005382348299672725606633271946615007) (874672064258270171772427026762556317751539451941737121549410369279793065786944164176815177538410383518092811298370361328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (874672064258270171772427026762556317751539451941737121549410369279793065786944164176815177538410383518092811298370361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (874672064258270171772427026762556317751539451941737121549410369279793065786944164176815177538410383518092811298370361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 874672064258270171772427026762556317751539451941737121549410369279793065786944164176815177538410383518092811298370361328125 + (5591085717052907968100279135384277420691948919341879480029523842403137324148053066254005382348299672725606633271946615007 : Int) * 1) * (874672064258270171772427026762556317751539451941737121549410369279793065786944164176815177538410383518092811298370361328125 : Int) = (880263149975323079740527305897940595172231400861079001029439893122196203111092217243069182920758683190818417931642307943132 : Int) * 1 * 874672064258270171772427026762556317751539451941737121549410369279793065786944164176815177538410383518092811298370361328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082F02LogY ^ 2) * q11EdgeS004G024082F02LogH1)) = N3.frac (880263149975323079740527305897940595172231400861079001029439893122196203111092217243069182920758683190818417931642307943132) (874672064258270171772427026762556317751539451941737121549410369279793065786944164176815177538410383518092811298370361328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (874672064258270171772427026762556317751539451941737121549410369279793065786944164176815177538410383518092811298370361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (874672064258270171772427026762556317751539451941737121549410369279793065786944164176815177538410383518092811298370361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (880263149975323079740527305897940595172231400861079001029439893122196203111092217243069182920758683190818417931642307943132 : Int) * 874672064258270171772427026762556317751539451941737121549410369279793065786944164176815177538410383518092811298370361328125 = (880263149975323079740527305897940595172231400861079001029439893122196203111092217243069182920758683190818417931642307943132 : Int) * 874672064258270171772427026762556317751539451941737121549410369279793065786944164176815177538410383518092811298370361328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082F02LogY ^ 2) * q11EdgeS004G024082F02LogH1)) = q11EdgeS004G024082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F02LogY ^ 2) 0 5 q11EdgeS004G024082F02LogH1 q11EdgeS004G024082F02LogH0 q11EdgeS004G024082F02LogH1_exact hBridge32
theorem q11EdgeS004G024082F02LogP0_exact : (q11EdgeS004G024082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G024082F02LogP0 := by
  have hBridge1 : q11EdgeS004G024082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G024082F02LogP1_exact : (q11EdgeS004G024082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G024082F02LogP1 := by
  have hBridge1 : q11EdgeS004G024082F02LogP1 = N3.frac (30822211420027123886001) (1625814176679630841800625) := rfl
  have hBridge2 : q11EdgeS004G024082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082F02LogY = N3.frac (175562556999) (1275074184775) := rfl
  have hInt4 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175562556999 : Int) * (175562556999 : Int) * (1625814176679630841800625 : Int) = (30822211420027123886001 : Int) * 1275074184775 * 1275074184775 := rfl
  have hBridge8 : (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) = N3.frac (30822211420027123886001) (1625814176679630841800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F02LogY ^ 2) = (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) := pow_two q11EdgeS004G024082F02LogY
  have hBridge10 : (q11EdgeS004G024082F02LogY ^ 2) = N3.frac (30822211420027123886001) (1625814176679630841800625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30822211420027123886001 : Int) * (1625814176679630841800625 : Int) = (30822211420027123886001 : Int) * 1 * 1625814176679630841800625 := rfl
  have hBridge15 : (q11EdgeS004G024082F02LogP0 * (q11EdgeS004G024082F02LogY ^ 2)) = N3.frac (30822211420027123886001) (1625814176679630841800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30822211420027123886001 : Int) * 1625814176679630841800625 = (30822211420027123886001 : Int) * 1625814176679630841800625 := rfl
  have hBridge19 : (q11EdgeS004G024082F02LogP0 * (q11EdgeS004G024082F02LogY ^ 2)) = q11EdgeS004G024082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F02LogY ^ 2) 0 q11EdgeS004G024082F02LogP0 q11EdgeS004G024082F02LogP1 q11EdgeS004G024082F02LogP0_exact hBridge19
theorem q11EdgeS004G024082F02LogP2_exact : (q11EdgeS004G024082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G024082F02LogP2 := by
  have hBridge1 : q11EdgeS004G024082F02LogP2 = N3.frac (950008716820850452697710336368031795243772001) (2643271737092465890554437062446626165792250390625) := rfl
  have hBridge2 : q11EdgeS004G024082F02LogP1 = N3.frac (30822211420027123886001) (1625814176679630841800625) := rfl
  have hBridge3 : q11EdgeS004G024082F02LogY = N3.frac (175562556999) (1275074184775) := rfl
  have hInt4 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175562556999 : Int) * (175562556999 : Int) * (1625814176679630841800625 : Int) = (30822211420027123886001 : Int) * 1275074184775 * 1275074184775 := rfl
  have hBridge8 : (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) = N3.frac (30822211420027123886001) (1625814176679630841800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F02LogY ^ 2) = (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) := pow_two q11EdgeS004G024082F02LogY
  have hBridge10 : (q11EdgeS004G024082F02LogY ^ 2) = N3.frac (30822211420027123886001) (1625814176679630841800625) := hBridge9.trans hBridge8
  have hInt11 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2643271737092465890554437062446626165792250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30822211420027123886001 : Int) * (30822211420027123886001 : Int) * (2643271737092465890554437062446626165792250390625 : Int) = (950008716820850452697710336368031795243772001 : Int) * 1625814176679630841800625 * 1625814176679630841800625 := rfl
  have hBridge15 : (q11EdgeS004G024082F02LogP1 * (q11EdgeS004G024082F02LogY ^ 2)) = N3.frac (950008716820850452697710336368031795243772001) (2643271737092465890554437062446626165792250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2643271737092465890554437062446626165792250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2643271737092465890554437062446626165792250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (950008716820850452697710336368031795243772001 : Int) * 2643271737092465890554437062446626165792250390625 = (950008716820850452697710336368031795243772001 : Int) * 2643271737092465890554437062446626165792250390625 := rfl
  have hBridge19 : (q11EdgeS004G024082F02LogP1 * (q11EdgeS004G024082F02LogY ^ 2)) = q11EdgeS004G024082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F02LogY ^ 2) 1 q11EdgeS004G024082F02LogP1 q11EdgeS004G024082F02LogP2 q11EdgeS004G024082F02LogP1_exact hBridge19
theorem q11EdgeS004G024082F02LogP3_exact : (q11EdgeS004G024082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G024082F02LogP3 := by
  have hBridge1 : q11EdgeS004G024082F02LogP3 = N3.frac (29281369520720930845386542376273632860363056911893386865760359658001) (4297468662981525063447821198296503584374883187810985138250467734619140625) := rfl
  have hBridge2 : q11EdgeS004G024082F02LogP2 = N3.frac (950008716820850452697710336368031795243772001) (2643271737092465890554437062446626165792250390625) := rfl
  have hBridge3 : q11EdgeS004G024082F02LogY = N3.frac (175562556999) (1275074184775) := rfl
  have hInt4 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175562556999 : Int) * (175562556999 : Int) * (1625814176679630841800625 : Int) = (30822211420027123886001 : Int) * 1275074184775 * 1275074184775 := rfl
  have hBridge8 : (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) = N3.frac (30822211420027123886001) (1625814176679630841800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F02LogY ^ 2) = (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) := pow_two q11EdgeS004G024082F02LogY
  have hBridge10 : (q11EdgeS004G024082F02LogY ^ 2) = N3.frac (30822211420027123886001) (1625814176679630841800625) := hBridge9.trans hBridge8
  have hInt11 : (2643271737092465890554437062446626165792250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4297468662981525063447821198296503584374883187810985138250467734619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (950008716820850452697710336368031795243772001 : Int) * (30822211420027123886001 : Int) * (4297468662981525063447821198296503584374883187810985138250467734619140625 : Int) = (29281369520720930845386542376273632860363056911893386865760359658001 : Int) * 2643271737092465890554437062446626165792250390625 * 1625814176679630841800625 := rfl
  have hBridge15 : (q11EdgeS004G024082F02LogP2 * (q11EdgeS004G024082F02LogY ^ 2)) = N3.frac (29281369520720930845386542376273632860363056911893386865760359658001) (4297468662981525063447821198296503584374883187810985138250467734619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4297468662981525063447821198296503584374883187810985138250467734619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4297468662981525063447821198296503584374883187810985138250467734619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29281369520720930845386542376273632860363056911893386865760359658001 : Int) * 4297468662981525063447821198296503584374883187810985138250467734619140625 = (29281369520720930845386542376273632860363056911893386865760359658001 : Int) * 4297468662981525063447821198296503584374883187810985138250467734619140625 := rfl
  have hBridge19 : (q11EdgeS004G024082F02LogP2 * (q11EdgeS004G024082F02LogY ^ 2)) = q11EdgeS004G024082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F02LogY ^ 2) 2 q11EdgeS004G024082F02LogP2 q11EdgeS004G024082F02LogP3 q11EdgeS004G024082F02LogP2_exact hBridge19
theorem q11EdgeS004G024082F02LogP4_exact : (q11EdgeS004G024082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G024082F02LogP4 := by
  have hBridge1 : q11EdgeS004G024082F02LogP4 = N3.frac (902516562035598825864536531279879972925763079760756897583467035760558391256968378471544001) (6986885476111822119286707435136967163250289530381524548741811912363241420496852087695465087890625) := rfl
  have hBridge2 : q11EdgeS004G024082F02LogP3 = N3.frac (29281369520720930845386542376273632860363056911893386865760359658001) (4297468662981525063447821198296503584374883187810985138250467734619140625) := rfl
  have hBridge3 : q11EdgeS004G024082F02LogY = N3.frac (175562556999) (1275074184775) := rfl
  have hInt4 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175562556999 : Int) * (175562556999 : Int) * (1625814176679630841800625 : Int) = (30822211420027123886001 : Int) * 1275074184775 * 1275074184775 := rfl
  have hBridge8 : (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) = N3.frac (30822211420027123886001) (1625814176679630841800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F02LogY ^ 2) = (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) := pow_two q11EdgeS004G024082F02LogY
  have hBridge10 : (q11EdgeS004G024082F02LogY ^ 2) = N3.frac (30822211420027123886001) (1625814176679630841800625) := hBridge9.trans hBridge8
  have hInt11 : (4297468662981525063447821198296503584374883187810985138250467734619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6986885476111822119286707435136967163250289530381524548741811912363241420496852087695465087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29281369520720930845386542376273632860363056911893386865760359658001 : Int) * (30822211420027123886001 : Int) * (6986885476111822119286707435136967163250289530381524548741811912363241420496852087695465087890625 : Int) = (902516562035598825864536531279879972925763079760756897583467035760558391256968378471544001 : Int) * 4297468662981525063447821198296503584374883187810985138250467734619140625 * 1625814176679630841800625 := rfl
  have hBridge15 : (q11EdgeS004G024082F02LogP3 * (q11EdgeS004G024082F02LogY ^ 2)) = N3.frac (902516562035598825864536531279879972925763079760756897583467035760558391256968378471544001) (6986885476111822119286707435136967163250289530381524548741811912363241420496852087695465087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6986885476111822119286707435136967163250289530381524548741811912363241420496852087695465087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6986885476111822119286707435136967163250289530381524548741811912363241420496852087695465087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (902516562035598825864536531279879972925763079760756897583467035760558391256968378471544001 : Int) * 6986885476111822119286707435136967163250289530381524548741811912363241420496852087695465087890625 = (902516562035598825864536531279879972925763079760756897583467035760558391256968378471544001 : Int) * 6986885476111822119286707435136967163250289530381524548741811912363241420496852087695465087890625 := rfl
  have hBridge19 : (q11EdgeS004G024082F02LogP3 * (q11EdgeS004G024082F02LogY ^ 2)) = q11EdgeS004G024082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F02LogY ^ 2) 3 q11EdgeS004G024082F02LogP3 q11EdgeS004G024082F02LogP4 q11EdgeS004G024082F02LogP3_exact hBridge19
theorem q11EdgeS004G024082F02LogP5_exact : (q11EdgeS004G024082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G024082F02LogP5 := by
  have hBridge1 : q11EdgeS004G024082F02LogP5 = N3.frac (27817556285137252333443177274478422856884881044226973480752273513256159624837669685641063618049215402105579430001) (11359377457899612620421130217695536594175837038204378201940394406231078776453820313984612695304030954780426120758056640625) := rfl
  have hBridge2 : q11EdgeS004G024082F02LogP4 = N3.frac (902516562035598825864536531279879972925763079760756897583467035760558391256968378471544001) (6986885476111822119286707435136967163250289530381524548741811912363241420496852087695465087890625) := rfl
  have hBridge3 : q11EdgeS004G024082F02LogY = N3.frac (175562556999) (1275074184775) := rfl
  have hInt4 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175562556999 : Int) * (175562556999 : Int) * (1625814176679630841800625 : Int) = (30822211420027123886001 : Int) * 1275074184775 * 1275074184775 := rfl
  have hBridge8 : (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) = N3.frac (30822211420027123886001) (1625814176679630841800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F02LogY ^ 2) = (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) := pow_two q11EdgeS004G024082F02LogY
  have hBridge10 : (q11EdgeS004G024082F02LogY ^ 2) = N3.frac (30822211420027123886001) (1625814176679630841800625) := hBridge9.trans hBridge8
  have hInt11 : (6986885476111822119286707435136967163250289530381524548741811912363241420496852087695465087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11359377457899612620421130217695536594175837038204378201940394406231078776453820313984612695304030954780426120758056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (902516562035598825864536531279879972925763079760756897583467035760558391256968378471544001 : Int) * (30822211420027123886001 : Int) * (11359377457899612620421130217695536594175837038204378201940394406231078776453820313984612695304030954780426120758056640625 : Int) = (27817556285137252333443177274478422856884881044226973480752273513256159624837669685641063618049215402105579430001 : Int) * 6986885476111822119286707435136967163250289530381524548741811912363241420496852087695465087890625 * 1625814176679630841800625 := rfl
  have hBridge15 : (q11EdgeS004G024082F02LogP4 * (q11EdgeS004G024082F02LogY ^ 2)) = N3.frac (27817556285137252333443177274478422856884881044226973480752273513256159624837669685641063618049215402105579430001) (11359377457899612620421130217695536594175837038204378201940394406231078776453820313984612695304030954780426120758056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11359377457899612620421130217695536594175837038204378201940394406231078776453820313984612695304030954780426120758056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11359377457899612620421130217695536594175837038204378201940394406231078776453820313984612695304030954780426120758056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27817556285137252333443177274478422856884881044226973480752273513256159624837669685641063618049215402105579430001 : Int) * 11359377457899612620421130217695536594175837038204378201940394406231078776453820313984612695304030954780426120758056640625 = (27817556285137252333443177274478422856884881044226973480752273513256159624837669685641063618049215402105579430001 : Int) * 11359377457899612620421130217695536594175837038204378201940394406231078776453820313984612695304030954780426120758056640625 := rfl
  have hBridge19 : (q11EdgeS004G024082F02LogP4 * (q11EdgeS004G024082F02LogY ^ 2)) = q11EdgeS004G024082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F02LogY ^ 2) 4 q11EdgeS004G024082F02LogP4 q11EdgeS004G024082F02LogP5 q11EdgeS004G024082F02LogP4_exact hBridge19
theorem q11EdgeS004G024082F02LogP6_exact : (q11EdgeS004G024082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G024082F02LogP6 := by
  have hBridge1 : q11EdgeS004G024082F02LogP6 = N3.frac (857398601009004715364778410393444003503270392775018565341903933139108699408509670066928956949866866804998837877668117923245397683316001) (18468236909308216647232537993893273304985432891367020479845904148660788986638408056500272708949448432277517602114380110499306755125522613525390625) := rfl
  have hBridge2 : q11EdgeS004G024082F02LogP5 = N3.frac (27817556285137252333443177274478422856884881044226973480752273513256159624837669685641063618049215402105579430001) (11359377457899612620421130217695536594175837038204378201940394406231078776453820313984612695304030954780426120758056640625) := rfl
  have hBridge3 : q11EdgeS004G024082F02LogY = N3.frac (175562556999) (1275074184775) := rfl
  have hInt4 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175562556999 : Int) * (175562556999 : Int) * (1625814176679630841800625 : Int) = (30822211420027123886001 : Int) * 1275074184775 * 1275074184775 := rfl
  have hBridge8 : (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) = N3.frac (30822211420027123886001) (1625814176679630841800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F02LogY ^ 2) = (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) := pow_two q11EdgeS004G024082F02LogY
  have hBridge10 : (q11EdgeS004G024082F02LogY ^ 2) = N3.frac (30822211420027123886001) (1625814176679630841800625) := hBridge9.trans hBridge8
  have hInt11 : (11359377457899612620421130217695536594175837038204378201940394406231078776453820313984612695304030954780426120758056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18468236909308216647232537993893273304985432891367020479845904148660788986638408056500272708949448432277517602114380110499306755125522613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27817556285137252333443177274478422856884881044226973480752273513256159624837669685641063618049215402105579430001 : Int) * (30822211420027123886001 : Int) * (18468236909308216647232537993893273304985432891367020479845904148660788986638408056500272708949448432277517602114380110499306755125522613525390625 : Int) = (857398601009004715364778410393444003503270392775018565341903933139108699408509670066928956949866866804998837877668117923245397683316001 : Int) * 11359377457899612620421130217695536594175837038204378201940394406231078776453820313984612695304030954780426120758056640625 * 1625814176679630841800625 := rfl
  have hBridge15 : (q11EdgeS004G024082F02LogP5 * (q11EdgeS004G024082F02LogY ^ 2)) = N3.frac (857398601009004715364778410393444003503270392775018565341903933139108699408509670066928956949866866804998837877668117923245397683316001) (18468236909308216647232537993893273304985432891367020479845904148660788986638408056500272708949448432277517602114380110499306755125522613525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18468236909308216647232537993893273304985432891367020479845904148660788986638408056500272708949448432277517602114380110499306755125522613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18468236909308216647232537993893273304985432891367020479845904148660788986638408056500272708949448432277517602114380110499306755125522613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (857398601009004715364778410393444003503270392775018565341903933139108699408509670066928956949866866804998837877668117923245397683316001 : Int) * 18468236909308216647232537993893273304985432891367020479845904148660788986638408056500272708949448432277517602114380110499306755125522613525390625 = (857398601009004715364778410393444003503270392775018565341903933139108699408509670066928956949866866804998837877668117923245397683316001 : Int) * 18468236909308216647232537993893273304985432891367020479845904148660788986638408056500272708949448432277517602114380110499306755125522613525390625 := rfl
  have hBridge19 : (q11EdgeS004G024082F02LogP5 * (q11EdgeS004G024082F02LogY ^ 2)) = q11EdgeS004G024082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F02LogY ^ 2) 5 q11EdgeS004G024082F02LogP5 q11EdgeS004G024082F02LogP6 q11EdgeS004G024082F02LogP5_exact hBridge19
def q11EdgeS004G024082F02LogPositive : QI := ⟨((3353208327779 : Rat) / 1099511627776), ((1676604163905 : Rat) / 549755813888)⟩
theorem q11EdgeS004G024082F02LogPositive_exact : logPos q11EdgeS004G024082F02LogArgument q11EdgeS004G024082F02LogK = q11EdgeS004G024082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G024082F02LogArgument q11EdgeS004G024082F02LogK q11EdgeS004G024082F02LogDown q11EdgeS004G024082F02LogUp q11EdgeS004G024082F02LogY q11EdgeS004G024082F02LogH0 q11EdgeS004G024082F02LogP6 q11EdgeS004G024082F02LogPositive
    q11EdgeS004G024082F02LogDown_exact q11EdgeS004G024082F02LogUp_exact q11EdgeS004G024082F02LogY_exact q11EdgeS004G024082F02LogH0_exact q11EdgeS004G024082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F02LogDown = N3.frac (725318370887) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G024082F02LogUp = N3.frac (1450636741775) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G024082F02LogY = N3.frac (175562556999) (1275074184775) := rfl
  have hBridge7 : q11EdgeS004G024082F02LogH0 = N3.frac (880263149975323079740527305897940595172231400861079001029439893122196203111092217243069182920758683190818417931642307943132) (874672064258270171772427026762556317751539451941737121549410369279793065786944164176815177538410383518092811298370361328125) := rfl
  have hBridge8 : q11EdgeS004G024082F02LogP6 = N3.frac (857398601009004715364778410393444003503270392775018565341903933139108699408509670066928956949866866804998837877668117923245397683316001) (18468236909308216647232537993893273304985432891367020479845904148660788986638408056500272708949448432277517602114380110499306755125522613525390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (725318370887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 725318370886 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G024082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1275074184775 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1275074184774 rfl
  have hInt15 : (0 : Int) * 1275074184775 ≤ (175562556999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175562556999 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G024082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (874672064258270171772427026762556317751539451941737121549410369279793065786944164176815177538410383518092811298370361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1115271769279580254324426607972443604352070027685860751056969511491363847238985773976196371455635511013727287829057497756481170654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (175562556999 : Int) * (880263149975323079740527305897940595172231400861079001029439893122196203111092217243069182920758683190818417931642307943132 : Int) * (1115271769279580254324426607972443604352070027685860751056969511491363847238985773976196371455635511013727287829057497756481170654296875 : Int) = (154541249441661943630386547272023104616640859535690799798873020913310038980752508518881624064226053618012241691582956373946022200580868 : Int) * 1275074184775 * 874672064258270171772427026762556317751539451941737121549410369279793065786944164176815177538410383518092811298370361328125 := rfl
  have hBridge21 : (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogH0) = N3.frac (154541249441661943630386547272023104616640859535690799798873020913310038980752508518881624064226053618012241691582956373946022200580868) (1115271769279580254324426607972443604352070027685860751056969511491363847238985773976196371455635511013727287829057497756481170654296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1115271769279580254324426607972443604352070027685860751056969511491363847238985773976196371455635511013727287829057497756481170654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1115271769279580254324426607972443604352070027685860751056969511491363847238985773976196371455635511013727287829057497756481170654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (154541249441661943630386547272023104616640859535690799798873020913310038980752508518881624064226053618012241691582956373946022200580868 : Int) * (1115271769279580254324426607972443604352070027685860751056969511491363847238985773976196371455635511013727287829057497756481170654296875 : Int) = (309082498883323887260773094544046209233281719071381599597746041826620077961505017037763248128452107236024483383165912747892044401161736 : Int) * 1 * 1115271769279580254324426607972443604352070027685860751056969511491363847238985773976196371455635511013727287829057497756481170654296875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogH0)) = N3.frac (309082498883323887260773094544046209233281719071381599597746041826620077961505017037763248128452107236024483383165912747892044401161736) (1115271769279580254324426607972443604352070027685860751056969511491363847238985773976196371455635511013727287829057497756481170654296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (18468236909308216647232537993893273304985432891367020479845904148660788986638408056500272708949448432277517602114380110499306755125522613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (23548372121367739950679112142417679387710570787210274773660245549976445925146266520345877363928898806472157553076706035699377978994326299236714839935302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175562556999 : Int) * (857398601009004715364778410393444003503270392775018565341903933139108699408509670066928956949866866804998837877668117923245397683316001 : Int) * (23548372121367739950679112142417679387710570787210274773660245549976445925146266520345877363928898806472157553076706035699377978994326299236714839935302734375 : Int) = (150527090760506249253488680751703626880957664014473314661121215184917056035963236536767899149394618988914149493026869142104823637841587976891240999 : Int) * 1275074184775 * 18468236909308216647232537993893273304985432891367020479845904148660788986638408056500272708949448432277517602114380110499306755125522613525390625 := rfl
  have hBridge31 : (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogP6) = N3.frac (150527090760506249253488680751703626880957664014473314661121215184917056035963236536767899149394618988914149493026869142104823637841587976891240999) (23548372121367739950679112142417679387710570787210274773660245549976445925146266520345877363928898806472157553076706035699377978994326299236714839935302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1275074184775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (175562556999 : Int) * (175562556999 : Int) * (1625814176679630841800625 : Int) = (30822211420027123886001 : Int) * 1275074184775 * 1275074184775 := rfl
  have hBridge36 : (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) = N3.frac (30822211420027123886001) (1625814176679630841800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G024082F02LogY ^ 2) = (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogY) := pow_two q11EdgeS004G024082F02LogY
  have hBridge38 : (q11EdgeS004G024082F02LogY ^ 2) = N3.frac (30822211420027123886001) (1625814176679630841800625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1625814176679630841800625 - (30822211420027123886001 : Int) * 1) * (1625814176679630841800625 : Int) = (1594991965259603717914624 : Int) * 1 * 1625814176679630841800625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G024082F02LogY ^ 2)) = N3.frac (1594991965259603717914624) (1625814176679630841800625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (23548372121367739950679112142417679387710570787210274773660245549976445925146266520345877363928898806472157553076706035699377978994326299236714839935302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1625814176679630841800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (23101941702360948597536580725665529509243678966612187754067294602592911308457554478730875005004500858760575819366054779412525815520296960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1594991965259603717914624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (150527090760506249253488680751703626880957664014473314661121215184917056035963236536767899149394618988914149493026869142104823637841587976891240999 : Int) * 1625814176679630841800625 * (23101941702360948597536580725665529509243678966612187754067294602592911308457554478730875005004500858760575819366054779412525815520296960000000000000000000000 : Int) = (150527090760506249253488680751703626880957664014473314661121215184917056035963236536767899149394618988914149493026869142104823637841587976891240999 : Int) * 23548372121367739950679112142417679387710570787210274773660245549976445925146266520345877363928898806472157553076706035699377978994326299236714839935302734375 * (1594991965259603717914624 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogP6) / ((1 : Rat) - (q11EdgeS004G024082F02LogY ^ 2))) = N3.frac (150527090760506249253488680751703626880957664014473314661121215184917056035963236536767899149394618988914149493026869142104823637841587976891240999) (23101941702360948597536580725665529509243678966612187754067294602592911308457554478730875005004500858760575819366054779412525815520296960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23101941702360948597536580725665529509243678966612187754067294602592911308457554478730875005004500858760575819366054779412525815520296960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (11550970851180474298768290362832764754621839483306093877033647301296455654228777239365437502502250429380287909683027389706262907760148480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (150527090760506249253488680751703626880957664014473314661121215184917056035963236536767899149394618988914149493026869142104823637841587976891240999 : Int) * (11550970851180474298768290362832764754621839483306093877033647301296455654228777239365437502502250429380287909683027389706262907760148480000000000000000000000 : Int) = (150527090760506249253488680751703626880957664014473314661121215184917056035963236536767899149394618988914149493026869142104823637841587976891240999 : Int) * 1 * 23101941702360948597536580725665529509243678966612187754067294602592911308457554478730875005004500858760575819366054779412525815520296960000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogP6) / ((1 : Rat) - (q11EdgeS004G024082F02LogY ^ 2)))) = N3.frac (150527090760506249253488680751703626880957664014473314661121215184917056035963236536767899149394618988914149493026869142104823637841587976891240999) (11550970851180474298768290362832764754621839483306093877033647301296455654228777239365437502502250429380287909683027389706262907760148480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS004G024082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G024082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G024082F02LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G024082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1450636741775 : Int) * 549755813888 - (725318370887 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G024082F02LogUp - q11EdgeS004G024082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1450636741774 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (725318370887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1450636741774 : Int) = (1 : Int) * 1099511627776 * (725318370887 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G024082F02LogUp - q11EdgeS004G024082F02LogDown) / q11EdgeS004G024082F02LogDown) = N3.frac (1) (1450636741774) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1115271769279580254324426607972443604352070027685860751056969511491363847238985773976196371455635511013727287829057497756481170654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (11550970851180474298768290362832764754621839483306093877033647301296455654228777239365437502502250429380287909683027389706262907760148480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (80856795958263320091378032539829353282352876383142657139235531109075189579601440675558062517515753005662015367781191727943840354321039360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((309082498883323887260773094544046209233281719071381599597746041826620077961505017037763248128452107236024483383165912747892044401161736 : Int) * 11550970851180474298768290362832764754621839483306093877033647301296455654228777239365437502502250429380287909683027389706262907760148480000000000000000000000 - (150527090760506249253488680751703626880957664014473314661121215184917056035963236536767899149394618988914149493026869142104823637841587976891240999 : Int) * 1115271769279580254324426607972443604352070027685860751056969511491363847238985773976196371455635511013727287829057497756481170654296875) * (80856795958263320091378032539829353282352876383142657139235531109075189579601440675558062517515753005662015367781191727943840354321039360000000000000000000000 : Int) = (22408368286276403024947022045788575280875224587343036681903854044142008261296080563552235974233426170138966898469309108671318496649420962164648838804527841519 : Int) * 1115271769279580254324426607972443604352070027685860751056969511491363847238985773976196371455635511013727287829057497756481170654296875 * 11550970851180474298768290362832764754621839483306093877033647301296455654228777239365437502502250429380287909683027389706262907760148480000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogP6) / ((1 : Rat) - (q11EdgeS004G024082F02LogY ^ 2))))) = N3.frac (22408368286276403024947022045788575280875224587343036681903854044142008261296080563552235974233426170138966898469309108671318496649420962164648838804527841519) (80856795958263320091378032539829353282352876383142657139235531109075189579601440675558062517515753005662015367781191727943840354321039360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G024082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (80856795958263320091378032539829353282352876383142657139235531109075189579601440675558062517515753005662015367781191727943840354321039360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (80856795958263320091378032539829353282352876383142657139235531109075189579601440675558062517515753005662015367781191727943840354321039360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((22408368286276403024947022045788575280875224587343036681903854044142008261296080563552235974233426170138966898469309108671318496649420962164648838804527841519 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 80856795958263320091378032539829353282352876383142657139235531109075189579601440675558062517515753005662015367781191727943840354321039360000000000000000000000) * (80856795958263320091378032539829353282352876383142657139235531109075189579601440675558062517515753005662015367781191727943840354321039360000000000000000000000 : Int) = (246591008876600409625319083467625931494147551107063109745530824999096102592406321899825151217809720678021120035354752513869912875946796239974849228357470453999 : Int) * 80856795958263320091378032539829353282352876383142657139235531109075189579601440675558062517515753005662015367781191727943840354321039360000000000000000000000 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogP6) / ((1 : Rat) - (q11EdgeS004G024082F02LogY ^ 2))))) + ((q11EdgeS004G024082F02LogK : Rat) * L2.lo)) = N3.frac (246591008876600409625319083467625931494147551107063109745530824999096102592406321899825151217809720678021120035354752513869912875946796239974849228357470453999) (80856795958263320091378032539829353282352876383142657139235531109075189579601440675558062517515753005662015367781191727943840354321039360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1115271769279580254324426607972443604352070027685860751056969511491363847238985773976196371455635511013727287829057497756481170654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (11550970851180474298768290362832764754621839483306093877033647301296455654228777239365437502502250429380287909683027389706262907760148480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (16171359191652664018275606507965870656470575276628531427847106221815037915920288135111612503503150601132403073556238345588768070864207872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((309082498883323887260773094544046209233281719071381599597746041826620077961505017037763248128452107236024483383165912747892044401161736 : Int) * 11550970851180474298768290362832764754621839483306093877033647301296455654228777239365437502502250429380287909683027389706262907760148480000000000000000000000 + (150527090760506249253488680751703626880957664014473314661121215184917056035963236536767899149394618988914149493026869142104823637841587976891240999 : Int) * 1115271769279580254324426607972443604352070027685860751056969511491363847238985773976196371455635511013727287829057497756481170654296875) * (16171359191652664018275606507965870656470575276628531427847106221815037915920288135111612503503150601132403073556238345588768070864207872000000000000000000000 : Int) = (4481673657676756459118821907067483362279815072735288795621296089879541054776983869611144257149635351646098312862821440314738932927777698618886214096201043101 : Int) * 1115271769279580254324426607972443604352070027685860751056969511491363847238985773976196371455635511013727287829057497756481170654296875 * 11550970851180474298768290362832764754621839483306093877033647301296455654228777239365437502502250429380287909683027389706262907760148480000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogP6) / ((1 : Rat) - (q11EdgeS004G024082F02LogY ^ 2))))) = N3.frac (4481673657676756459118821907067483362279815072735288795621296089879541054776983869611144257149635351646098312862821440314738932927777698618886214096201043101) (16171359191652664018275606507965870656470575276628531427847106221815037915920288135111612503503150601132403073556238345588768070864207872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (16171359191652664018275606507965870656470575276628531427847106221815037915920288135111612503503150601132403073556238345588768070864207872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1450636741774 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (16171359191652664018275606507965870656470575276628531427847106221815037915920288135111612503503150601132403073556238345588768070864207872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4481673657676756459118821907067483362279815072735288795621296089879541054776983869611144257149635351646098312862821440314738932927777698618886214096201043101 : Int) * 1450636741774 + (1 : Int) * 16171359191652664018275606507965870656470575276628531427847106221815037915920288135111612503503150601132403073556238345588768070864207872000000000000000000000) * (16171359191652664018275606507965870656470575276628531427847106221815037915920288135111612503503150601132403073556238345588768070864207872000000000000000000000 : Int) = (4481673657687904225286578368851758620124629869884138841384350836613853040777797260529726212164470577939336590529032830006755993678597026618886214096201043101 : Int) * 16171359191652664018275606507965870656470575276628531427847106221815037915920288135111612503503150601132403073556238345588768070864207872000000000000000000000 * 1450636741774 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogP6) / ((1 : Rat) - (q11EdgeS004G024082F02LogY ^ 2))))) + ((q11EdgeS004G024082F02LogUp - q11EdgeS004G024082F02LogDown) / q11EdgeS004G024082F02LogDown)) = N3.frac (4481673657687904225286578368851758620124629869884138841384350836613853040777797260529726212164470577939336590529032830006755993678597026618886214096201043101) (16171359191652664018275606507965870656470575276628531427847106221815037915920288135111612503503150601132403073556238345588768070864207872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G024082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (16171359191652664018275606507965870656470575276628531427847106221815037915920288135111612503503150601132403073556238345588768070864207872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3234271838330532803655121301593174131294115055325706285569421244363007583184057627022322500700630120226480614711247669117753614172841574400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4481673657687904225286578368851758620124629869884138841384350836613853040777797260529726212164470577939336590529032830006755993678597026618886214096201043101 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 16171359191652664018275606507965870656470575276628531427847106221815037915920288135111612503503150601132403073556238345588768070864207872000000000000000000000) * (3234271838330532803655121301593174131294115055325706285569421244363007583184057627022322500700630120226480614711247669117753614172841574400000000000000000000 : Int) = (9863640355150541109085135217997168103770439519972003387347125465742237206542246790534313882508682126411242733584026822690200896366459407112656272858049279417 : Int) * 16171359191652664018275606507965870656470575276628531427847106221815037915920288135111612503503150601132403073556238345588768070864207872000000000000000000000 * 125000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogP6) / ((1 : Rat) - (q11EdgeS004G024082F02LogY ^ 2))))) + ((q11EdgeS004G024082F02LogUp - q11EdgeS004G024082F02LogDown) / q11EdgeS004G024082F02LogDown)) + ((q11EdgeS004G024082F02LogK : Rat) * L2.hi)) = N3.frac (9863640355150541109085135217997168103770439519972003387347125465742237206542246790534313882508682126411242733584026822690200896366459407112656272858049279417) (3234271838330532803655121301593174131294115055325706285569421244363007583184057627022322500700630120226480614711247669117753614172841574400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (80856795958263320091378032539829353282352876383142657139235531109075189579601440675558062517515753005662015367781191727943840354321039360000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3353208327779 : Int) * 80856795958263320091378032539829353282352876383142657139235531109075189579601440675558062517515753005662015367781191727943840354321039360000000000000000000000 ≤ (246591008876600409625319083467625931494147551107063109745530824999096102592406321899825151217809720678021120035354752513869912875946796239974849228357470453999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61028063680617758269564601460924287942619596410415295257399788641415551882465933299177670720968406323021018516383502807372241724102414931499877686266218676224 rfl
  have hInt114 : (246591008876600409625319083467625931494147551107063109745530824999096102592406321899825151217809720678021120035354752513869912875946796239974849228357470453999 : Int) * 1099511627776 < ((3353208327779 : Int)+1) * 80856795958263320091378032539829353282352876383142657139235531109075189579601440675558062517515753005662015367781191727943840354321039360000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19828732277645561821813431078905065339733279972727361881835742467659637697135507376380391796547346682640996851397688920571598630218624428500122313733781323775 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogP6) / ((1 : Rat) - (q11EdgeS004G024082F02LogY ^ 2))))) + ((q11EdgeS004G024082F02LogK : Rat) * L2.lo))) = N3.frac (3353208327779) 1099511627776 := root129_rdn_cert (3353208327779 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3234271838330532803655121301593174131294115055325706285569421244363007583184057627022322500700630120226480614711247669117753614172841574400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3353208327810 : Int)-1) * 3234271838330532803655121301593174131294115055325706285569421244363007583184057627022322500700630120226480614711247669117753614172841574400000000000000000000 < (9863640355150541109085135217997168103770439519972003387347125465742237206542246790534313882508682126411242733584026822690200896366459407112656272858049279417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 547907604991582850827915929647477804214412683704124998348729614576541797680521250560342905726808772968032342556592033359808128565708291730970995809522286591 rfl
  have hInt118 : (9863640355150541109085135217997168103770439519972003387347125465742237206542246790534313882508682126411242733584026822690200896366459407112656272858049279417 : Int) * 1099511627776 ≤ (3353208327810 : Int) * 3234271838330532803655121301593174131294115055325706285569421244363007583184057627022322500700630120226480614711247669117753614172841574400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2686364233338949952827205371945696327079702371621581287220691629786465785503536376461979594973821347258448272154655635757945485607133282669029004190477713408 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogP6) / ((1 : Rat) - (q11EdgeS004G024082F02LogY ^ 2))))) + ((q11EdgeS004G024082F02LogUp - q11EdgeS004G024082F02LogDown) / q11EdgeS004G024082F02LogDown)) + ((q11EdgeS004G024082F02LogK : Rat) * L2.hi))) = N3.frac (3353208327810) 1099511627776 := root129_rup_cert (3353208327810 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G024082F02LogPositive.lo = N3.frac (3353208327779) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G024082F02LogPositive.hi = N3.frac (1676604163905) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3353208327779 : Int) * 1099511627776 = (3353208327779 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogP6) / ((1 : Rat) - (q11EdgeS004G024082F02LogY ^ 2))))) + ((q11EdgeS004G024082F02LogK : Rat) * L2.lo))) = q11EdgeS004G024082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3353208327810 : Int) * 549755813888 = (1676604163905 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G024082F02LogY * q11EdgeS004G024082F02LogP6) / ((1 : Rat) - (q11EdgeS004G024082F02LogY ^ 2))))) + ((q11EdgeS004G024082F02LogUp - q11EdgeS004G024082F02LogDown) / q11EdgeS004G024082F02LogDown)) + ((q11EdgeS004G024082F02LogK : Rat) * L2.hi))) = q11EdgeS004G024082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G024082F02LogValue : QI := ⟨((3353208327779 : Rat) / 1099511627776), ((1676604163905 : Rat) / 549755813888)⟩
theorem q11EdgeS004G024082F02LogValue_exact : logI q11EdgeS004G024082F02LogArgument = q11EdgeS004G024082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G024082F02LogArgument q11EdgeS004G024082F02LogK q11EdgeS004G024082F02LogPositive q11EdgeS004G024082F02LogValue q11EdgeS004G024082F02LogK_exact q11EdgeS004G024082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F02LogArgument = N3.frac (731831355764051755855234517576540874843406601) (34668271096992912541193318904224190025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34668271096992912541193318904224190025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34668271096992912541193318904224190024999999 rfl
  have hInt7 : (0 : Int) * 34668271096992912541193318904224190025000000 < (731831355764051755855234517576540874843406601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 731831355764051755855234517576540874843406600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G024082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082F02LogPositive.lo = N3.frac (3353208327779) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G024082F02LogPositive.hi = N3.frac (1676604163905) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G024082F02LogValue.lo = N3.frac (3353208327779) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G024082F02LogValue.hi = N3.frac (1676604163905) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3353208327779 : Int) * 1099511627776 = (3353208327779 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G024082F02LogPositive.lo = q11EdgeS004G024082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1676604163905 : Int) * 549755813888 = (1676604163905 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G024082F02LogPositive.hi = q11EdgeS004G024082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G024082F02AtanMagnitude : Rat := ((26618567944433760397949 : Rat) / 4825266453950000000000)
def q11EdgeS004G024082F02AtanReduced : Rat := ((4825266453950000000000 : Rat) / 26618567944433760397949)
def q11EdgeS004G024082F02AtanRatio : Rat := ((-7317502128633760397949 : Rat) / 111299538231685041591796)
def q11EdgeS004G024082F02AtanDown : Rat := ((-72288518035 : Rat) / 1099511627776)
def q11EdgeS004G024082F02AtanUp : Rat := ((-36144259017 : Rat) / 549755813888)
def q11EdgeS004G024082F02AtanIndex : Nat := 1
theorem q11EdgeS004G024082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G024082F02AtanArgument = q11EdgeS004G024082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G024082F02AtanArgument = N3.frac (26618567944433760397949) (4825266453950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt5 : (0 : Int) * 4825266453950000000000 ≤ (26618567944433760397949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26618567944433760397949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G024082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G024082F02AtanMagnitude = N3.frac (26618567944433760397949) (4825266453950000000000) := rfl
  have hInt8 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (26618567944433760397949 : Int) * 4825266453950000000000 = (26618567944433760397949 : Int) * 4825266453950000000000 := rfl
  have hBridge11 : q11EdgeS004G024082F02AtanArgument = q11EdgeS004G024082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G024082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G024082F02AtanMagnitude = q11EdgeS004G024082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G024082F02AtanMagnitude = N3.frac (26618567944433760397949) (4825266453950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt5 : (1 : Int) * 4825266453950000000000 < (26618567944433760397949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21793301490483760397948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G024082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26618567944433760397949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (26618567944433760397949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4825266453950000000000 * (26618567944433760397949 : Int) = (4825266453950000000000 : Int) * 1 * (26618567944433760397949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G024082F02AtanMagnitude) = N3.frac (4825266453950000000000) (26618567944433760397949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G024082F02AtanReduced = N3.frac (4825266453950000000000) (26618567944433760397949) := rfl
  have hInt14 : (26618567944433760397949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (26618567944433760397949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4825266453950000000000 : Int) * 26618567944433760397949 = (4825266453950000000000 : Int) * 26618567944433760397949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G024082F02AtanMagnitude) = q11EdgeS004G024082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G024082F02AtanIndex_exact : atIdx q11EdgeS004G024082F02AtanReduced = q11EdgeS004G024082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G024082F02AtanReduced = N3.frac (4825266453950000000000) (26618567944433760397949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (26618567944433760397949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26618567944433760397948 rfl
  have hInt12 : (1 : Int) * 26618567944433760397949 ≤ (4825266453950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11983563687166239602051 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (26618567944433760397949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26618567944433760397948 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (4825266453950000000000 : Int) * 8 < (3 : Int) * 26618567944433760397949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41253572201701281193846 rfl
  have hBridge25 : q11EdgeS004G024082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G024082F02AtanIndex]
theorem q11EdgeS004G024082F02AtanRatio_exact : (q11EdgeS004G024082F02AtanReduced - (q11EdgeS004G024082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G024082F02AtanReduced * ((q11EdgeS004G024082F02AtanIndex : Rat) / 4)) = q11EdgeS004G024082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G024082F02AtanReduced = N3.frac (4825266453950000000000) (26618567944433760397949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G024082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G024082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G024082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G024082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (26618567944433760397949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106474271777735041591796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4825266453950000000000 : Int) * 4 - (1 : Int) * 26618567944433760397949) * (106474271777735041591796 : Int) = (-7317502128633760397949 : Int) * 26618567944433760397949 * 4 := rfl
  have hBridge16 : (q11EdgeS004G024082F02AtanReduced - ((q11EdgeS004G024082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-7317502128633760397949) (106474271777735041591796) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (26618567944433760397949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26618567944433760397949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4825266453950000000000 : Int) * (1 : Int) * (26618567944433760397949 : Int) = (1206316613487500000000 : Int) * 26618567944433760397949 * 4 := rfl
  have hBridge22 : (q11EdgeS004G024082F02AtanReduced * ((q11EdgeS004G024082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1206316613487500000000) (26618567944433760397949) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26618567944433760397949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26618567944433760397949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 26618567944433760397949 + (1206316613487500000000 : Int) * 1) * (26618567944433760397949 : Int) = (27824884557921260397949 : Int) * 1 * 26618567944433760397949 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G024082F02AtanReduced * ((q11EdgeS004G024082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (27824884557921260397949) (26618567944433760397949) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (106474271777735041591796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (26618567944433760397949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (111299538231685041591796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27824884557921260397949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-7317502128633760397949 : Int) * 26618567944433760397949 * (111299538231685041591796 : Int) = (-7317502128633760397949 : Int) * 106474271777735041591796 * (27824884557921260397949 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G024082F02AtanReduced - ((q11EdgeS004G024082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082F02AtanReduced * ((q11EdgeS004G024082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-7317502128633760397949) (111299538231685041591796) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G024082F02AtanRatio = N3.frac (-7317502128633760397949) (111299538231685041591796) := rfl
  have hInt35 : (111299538231685041591796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (111299538231685041591796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-7317502128633760397949 : Int) * 111299538231685041591796 = (-7317502128633760397949 : Int) * 111299538231685041591796 := rfl
  have hBridge38 : ((q11EdgeS004G024082F02AtanReduced - ((q11EdgeS004G024082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082F02AtanReduced * ((q11EdgeS004G024082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G024082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G024082F02AtanDown_exact : rdn q11EdgeS004G024082F02AtanRatio = q11EdgeS004G024082F02AtanDown := by
  have hBridge1 : q11EdgeS004G024082F02AtanRatio = N3.frac (-7317502128633760397949) (111299538231685041591796) := rfl
  have hInt2 : 0 < (111299538231685041591796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-72288518035 : Int) * 111299538231685041591796 ≤ (-7317502128633760397949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39885303451399732209436 rfl
  have hInt4 : (-7317502128633760397949 : Int) * 1099511627776 < ((-72288518035 : Int)+1) * 111299538231685041591796 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71414234780285309382359 rfl
  have hBridge5 : (rdn q11EdgeS004G024082F02AtanRatio) = N3.frac (-72288518035) 1099511627776 := root129_rdn_cert (-72288518035 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082F02AtanDown = N3.frac (-72288518035) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-72288518035 : Int) * 1099511627776 = (-72288518035 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G024082F02AtanRatio) = q11EdgeS004G024082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G024082F02AtanUp_exact : rup q11EdgeS004G024082F02AtanRatio = q11EdgeS004G024082F02AtanUp := by
  have hBridge1 : q11EdgeS004G024082F02AtanRatio = N3.frac (-7317502128633760397949) (111299538231685041591796) := rfl
  have hInt2 : 0 < (111299538231685041591796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-72288518034 : Int)-1) * 111299538231685041591796 < (-7317502128633760397949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39885303451399732209435 rfl
  have hInt4 : (-7317502128633760397949 : Int) * 1099511627776 ≤ (-72288518034 : Int) * 111299538231685041591796 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71414234780285309382360 rfl
  have hBridge5 : (rup q11EdgeS004G024082F02AtanRatio) = N3.frac (-72288518034) 1099511627776 := root129_rup_cert (-72288518034 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082F02AtanUp = N3.frac (-36144259017) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-72288518034 : Int) * 549755813888 = (-36144259017 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G024082F02AtanRatio) = q11EdgeS004G024082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G024082F02AtanH0 : Rat := ((1786927438338455247104753775527399362874557824262070258682311316763491593279076555882833785554957236713528372039888639467593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G024082F02AtanH1 : Rat := ((492137264724774155709874803098102719013189220162191128266001528710460180861412318061989812301994271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G024082F02AtanH2 : Rat := ((1220657233760516675882942150189704965094816396424972062682314070648444660893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G024082F02AtanH3 : Rat := ((144203942739368596098163777417464858581297503722799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G024082F02AtanH4 : Rat := ((13251153347203652239416911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G024082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082F02AtanP1 : Rat := ((5225629839696520261225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G024082F02AtanP2 : Rat := ((27307207221526680042536009859846942238500625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G024082F02AtanP3 : Rat := ((142697356895586125472144931982148565033468088466627316577325765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G024082F02AtanP4 : Rat := ((745683566239398864962669223061884971255188852299369555045449539910680199560048125390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G024082F02AtanP5 : Rat := ((3896666294711919438519911601429899916497104064675315063273918941309140375893605192082263381230024680166015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G024082F02AtanP6 : Rat := ((20362535664986281152393175023513404226422737330819680851454023592853061096439417479128010648808803883365551275782664654492431640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G024082F02AtanH6_exact : hsum (-q11EdgeS004G024082F02AtanDown ^ 2) 6 0 = q11EdgeS004G024082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G024082F02AtanDown = N3.frac (-72288518035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-72288518035 : Int) * (-72288518035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225629839696520261225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F02AtanDown ^ 2) = (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) := pow_two q11EdgeS004G024082F02AtanDown
  have hBridge8 : (q11EdgeS004G024082F02AtanDown ^ 2) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F02AtanDown ^ 2)) = N3.frac (-5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G024082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G024082F02AtanH5_exact : hsum (-q11EdgeS004G024082F02AtanDown ^ 2) 5 1 = q11EdgeS004G024082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G024082F02AtanDown = N3.frac (-72288518035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-72288518035 : Int) * (-72288518035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225629839696520261225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F02AtanDown ^ 2) = (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) := pow_two q11EdgeS004G024082F02AtanDown
  have hBridge8 : (q11EdgeS004G024082F02AtanDown ^ 2) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F02AtanDown ^ 2)) = N3.frac (-5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5225629839696520261225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F02AtanDown ^ 2)) * q11EdgeS004G024082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082F02AtanDown ^ 2)) * q11EdgeS004G024082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082F02AtanDown ^ 2)) * q11EdgeS004G024082F02AtanH6)) = q11EdgeS004G024082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F02AtanDown ^ 2) 5 0 q11EdgeS004G024082F02AtanH6 q11EdgeS004G024082F02AtanH5 q11EdgeS004G024082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b1b0491b50324447 : q11EdgeS004G024082F02AtanH4 = N3.frac (13251153347203652239416911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G024082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F02AtanH4_exact : hsum (-q11EdgeS004G024082F02AtanDown ^ 2) 4 2 = q11EdgeS004G024082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G024082F02AtanDown = N3.frac (-72288518035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-72288518035 : Int) * (-72288518035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225629839696520261225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F02AtanDown ^ 2) = (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) := pow_two q11EdgeS004G024082F02AtanDown
  have hBridge8 : (q11EdgeS004G024082F02AtanDown ^ 2) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F02AtanDown ^ 2)) = N3.frac (-5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F02AtanH4 = N3.frac (13251153347203652239416911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b1b0491b50324447
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5225629839696520261225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5225629839696520261225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F02AtanDown ^ 2)) * q11EdgeS004G024082F02AtanH5) = N3.frac (-5225629839696520261225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5225629839696520261225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13251153347203652239416911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082F02AtanDown ^ 2)) * q11EdgeS004G024082F02AtanH5)) = N3.frac (13251153347203652239416911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13251153347203652239416911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13251153347203652239416911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082F02AtanDown ^ 2)) * q11EdgeS004G024082F02AtanH5)) = q11EdgeS004G024082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F02AtanDown ^ 2) 4 1 q11EdgeS004G024082F02AtanH5 q11EdgeS004G024082F02AtanH4 q11EdgeS004G024082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3a493b0494c8f4c3 : q11EdgeS004G024082F02AtanH3 = N3.frac (144203942739368596098163777417464858581297503722799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G024082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F02AtanH3_exact : hsum (-q11EdgeS004G024082F02AtanDown ^ 2) 3 3 = q11EdgeS004G024082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G024082F02AtanDown = N3.frac (-72288518035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-72288518035 : Int) * (-72288518035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225629839696520261225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F02AtanDown ^ 2) = (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) := pow_two q11EdgeS004G024082F02AtanDown
  have hBridge8 : (q11EdgeS004G024082F02AtanDown ^ 2) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F02AtanDown ^ 2)) = N3.frac (-5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F02AtanH3 = N3.frac (144203942739368596098163777417464858581297503722799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3a493b0494c8f4c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F02AtanH4 = N3.frac (13251153347203652239416911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b1b0491b50324447
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5225629839696520261225 : Int) * (13251153347203652239416911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-69245622341541829143003003063880052091402575975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F02AtanDown ^ 2)) * q11EdgeS004G024082F02AtanH4) = N3.frac (-69245622341541829143003003063880052091402575975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-69245622341541829143003003063880052091402575975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144203942739368596098163777417464858581297503722799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082F02AtanDown ^ 2)) * q11EdgeS004G024082F02AtanH4)) = N3.frac (144203942739368596098163777417464858581297503722799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144203942739368596098163777417464858581297503722799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144203942739368596098163777417464858581297503722799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082F02AtanDown ^ 2)) * q11EdgeS004G024082F02AtanH4)) = q11EdgeS004G024082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F02AtanDown ^ 2) 3 2 q11EdgeS004G024082F02AtanH4 q11EdgeS004G024082F02AtanH3 q11EdgeS004G024082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f389ec0c53d83656 : q11EdgeS004G024082F02AtanH2 = N3.frac (1220657233760516675882942150189704965094816396424972062682314070648444660893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G024082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F02AtanH2_exact : hsum (-q11EdgeS004G024082F02AtanDown ^ 2) 2 4 = q11EdgeS004G024082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G024082F02AtanDown = N3.frac (-72288518035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-72288518035 : Int) * (-72288518035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225629839696520261225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F02AtanDown ^ 2) = (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) := pow_two q11EdgeS004G024082F02AtanDown
  have hBridge8 : (q11EdgeS004G024082F02AtanDown ^ 2) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F02AtanDown ^ 2)) = N3.frac (-5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F02AtanH2 = N3.frac (1220657233760516675882942150189704965094816396424972062682314070648444660893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f389ec0c53d83656
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F02AtanH3 = N3.frac (144203942739368596098163777417464858581297503722799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3a493b0494c8f4c3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5225629839696520261225 : Int) * (144203942739368596098163777417464858581297503722799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-753556426180732903656603565027513274725988821966375059191805369468168775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F02AtanDown ^ 2)) * q11EdgeS004G024082F02AtanH3) = N3.frac (-753556426180732903656603565027513274725988821966375059191805369468168775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-753556426180732903656603565027513274725988821966375059191805369468168775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220657233760516675882942150189704965094816396424972062682314070648444660893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082F02AtanDown ^ 2)) * q11EdgeS004G024082F02AtanH3)) = N3.frac (1220657233760516675882942150189704965094816396424972062682314070648444660893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220657233760516675882942150189704965094816396424972062682314070648444660893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220657233760516675882942150189704965094816396424972062682314070648444660893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082F02AtanDown ^ 2)) * q11EdgeS004G024082F02AtanH3)) = q11EdgeS004G024082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F02AtanDown ^ 2) 2 3 q11EdgeS004G024082F02AtanH3 q11EdgeS004G024082F02AtanH2 q11EdgeS004G024082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ea1ba795be6c998a : q11EdgeS004G024082F02AtanH1 = N3.frac (492137264724774155709874803098102719013189220162191128266001528710460180861412318061989812301994271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G024082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F02AtanH1_exact : hsum (-q11EdgeS004G024082F02AtanDown ^ 2) 1 5 = q11EdgeS004G024082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G024082F02AtanDown = N3.frac (-72288518035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-72288518035 : Int) * (-72288518035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225629839696520261225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F02AtanDown ^ 2) = (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) := pow_two q11EdgeS004G024082F02AtanDown
  have hBridge8 : (q11EdgeS004G024082F02AtanDown ^ 2) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F02AtanDown ^ 2)) = N3.frac (-5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F02AtanH1 = N3.frac (492137264724774155709874803098102719013189220162191128266001528710460180861412318061989812301994271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea1ba795be6c998a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F02AtanH2 = N3.frac (1220657233760516675882942150189704965094816396424972062682314070648444660893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f389ec0c53d83656
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5225629839696520261225 : Int) * (1220657233760516675882942150189704965094816396424972062682314070648444660893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1275740572956073323375211027063819460035524502195661591765082696472575793915648993314429780354785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F02AtanDown ^ 2)) * q11EdgeS004G024082F02AtanH2) = N3.frac (-1275740572956073323375211027063819460035524502195661591765082696472575793915648993314429780354785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1275740572956073323375211027063819460035524502195661591765082696472575793915648993314429780354785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492137264724774155709874803098102719013189220162191128266001528710460180861412318061989812301994271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082F02AtanDown ^ 2)) * q11EdgeS004G024082F02AtanH2)) = N3.frac (492137264724774155709874803098102719013189220162191128266001528710460180861412318061989812301994271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492137264724774155709874803098102719013189220162191128266001528710460180861412318061989812301994271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492137264724774155709874803098102719013189220162191128266001528710460180861412318061989812301994271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082F02AtanDown ^ 2)) * q11EdgeS004G024082F02AtanH2)) = q11EdgeS004G024082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F02AtanDown ^ 2) 1 4 q11EdgeS004G024082F02AtanH2 q11EdgeS004G024082F02AtanH1 q11EdgeS004G024082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7eb2baf5f9df2d69 : q11EdgeS004G024082F02AtanH0 = N3.frac (1786927438338455247104753775527399362874557824262070258682311316763491593279076555882833785554957236713528372039888639467593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G024082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F02AtanH0_exact : hsum (-q11EdgeS004G024082F02AtanDown ^ 2) 0 6 = q11EdgeS004G024082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G024082F02AtanDown = N3.frac (-72288518035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-72288518035 : Int) * (-72288518035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225629839696520261225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F02AtanDown ^ 2) = (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) := pow_two q11EdgeS004G024082F02AtanDown
  have hBridge8 : (q11EdgeS004G024082F02AtanDown ^ 2) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F02AtanDown ^ 2)) = N3.frac (-5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F02AtanH0 = N3.frac (1786927438338455247104753775527399362874557824262070258682311316763491593279076555882833785554957236713528372039888639467593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7eb2baf5f9df2d69
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F02AtanH1 = N3.frac (492137264724774155709874803098102719013189220162191128266001528710460180861412318061989812301994271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea1ba795be6c998a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5225629839696520261225 : Int) * (492137264724774155709874803098102719013189220162191128266001528710460180861412318061989812301994271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2571727175772405526798210670687866035928290168581635709335617319177208778594391995510444268178280471552526137225373441975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F02AtanDown ^ 2)) * q11EdgeS004G024082F02AtanH1) = N3.frac (-2571727175772405526798210670687866035928290168581635709335617319177208778594391995510444268178280471552526137225373441975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2571727175772405526798210670687866035928290168581635709335617319177208778594391995510444268178280471552526137225373441975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1786927438338455247104753775527399362874557824262070258682311316763491593279076555882833785554957236713528372039888639467593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082F02AtanDown ^ 2)) * q11EdgeS004G024082F02AtanH1)) = N3.frac (1786927438338455247104753775527399362874557824262070258682311316763491593279076555882833785554957236713528372039888639467593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1786927438338455247104753775527399362874557824262070258682311316763491593279076555882833785554957236713528372039888639467593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1786927438338455247104753775527399362874557824262070258682311316763491593279076555882833785554957236713528372039888639467593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082F02AtanDown ^ 2)) * q11EdgeS004G024082F02AtanH1)) = q11EdgeS004G024082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F02AtanDown ^ 2) 0 5 q11EdgeS004G024082F02AtanH1 q11EdgeS004G024082F02AtanH0 q11EdgeS004G024082F02AtanH1_exact hBridge33
theorem q11EdgeS004G024082F02AtanP0_exact : (q11EdgeS004G024082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G024082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G024082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_141a3d0a3237d786 : q11EdgeS004G024082F02AtanP1 = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G024082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F02AtanP1_exact : (q11EdgeS004G024082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G024082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G024082F02AtanP1 = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_141a3d0a3237d786
  have hBridge2 : q11EdgeS004G024082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082F02AtanDown = N3.frac (-72288518035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-72288518035 : Int) * (-72288518035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225629839696520261225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F02AtanDown ^ 2) = (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) := pow_two q11EdgeS004G024082F02AtanDown
  have hBridge10 : (q11EdgeS004G024082F02AtanDown ^ 2) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5225629839696520261225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225629839696520261225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F02AtanP0 * (q11EdgeS004G024082F02AtanDown ^ 2)) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5225629839696520261225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5225629839696520261225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F02AtanP0 * (q11EdgeS004G024082F02AtanDown ^ 2)) = q11EdgeS004G024082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F02AtanDown ^ 2) 0 q11EdgeS004G024082F02AtanP0 q11EdgeS004G024082F02AtanP1 q11EdgeS004G024082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_af14d313bc86c017 : q11EdgeS004G024082F02AtanP2 = N3.frac (27307207221526680042536009859846942238500625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G024082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F02AtanP2_exact : (q11EdgeS004G024082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G024082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G024082F02AtanP2 = N3.frac (27307207221526680042536009859846942238500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af14d313bc86c017
  have hBridge2 : q11EdgeS004G024082F02AtanP1 = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_141a3d0a3237d786
  have hBridge3 : q11EdgeS004G024082F02AtanDown = N3.frac (-72288518035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-72288518035 : Int) * (-72288518035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225629839696520261225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F02AtanDown ^ 2) = (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) := pow_two q11EdgeS004G024082F02AtanDown
  have hBridge10 : (q11EdgeS004G024082F02AtanDown ^ 2) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5225629839696520261225 : Int) * (5225629839696520261225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (27307207221526680042536009859846942238500625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F02AtanP1 * (q11EdgeS004G024082F02AtanDown ^ 2)) = N3.frac (27307207221526680042536009859846942238500625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27307207221526680042536009859846942238500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (27307207221526680042536009859846942238500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F02AtanP1 * (q11EdgeS004G024082F02AtanDown ^ 2)) = q11EdgeS004G024082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F02AtanDown ^ 2) 1 q11EdgeS004G024082F02AtanP1 q11EdgeS004G024082F02AtanP2 q11EdgeS004G024082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8b96af7ab2d28db5 : q11EdgeS004G024082F02AtanP3 = N3.frac (142697356895586125472144931982148565033468088466627316577325765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G024082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F02AtanP3_exact : (q11EdgeS004G024082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G024082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G024082F02AtanP3 = N3.frac (142697356895586125472144931982148565033468088466627316577325765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8b96af7ab2d28db5
  have hBridge2 : q11EdgeS004G024082F02AtanP2 = N3.frac (27307207221526680042536009859846942238500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af14d313bc86c017
  have hBridge3 : q11EdgeS004G024082F02AtanDown = N3.frac (-72288518035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-72288518035 : Int) * (-72288518035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225629839696520261225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F02AtanDown ^ 2) = (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) := pow_two q11EdgeS004G024082F02AtanDown
  have hBridge10 : (q11EdgeS004G024082F02AtanDown ^ 2) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27307207221526680042536009859846942238500625 : Int) * (5225629839696520261225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (142697356895586125472144931982148565033468088466627316577325765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F02AtanP2 * (q11EdgeS004G024082F02AtanDown ^ 2)) = N3.frac (142697356895586125472144931982148565033468088466627316577325765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142697356895586125472144931982148565033468088466627316577325765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (142697356895586125472144931982148565033468088466627316577325765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F02AtanP2 * (q11EdgeS004G024082F02AtanDown ^ 2)) = q11EdgeS004G024082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F02AtanDown ^ 2) 2 q11EdgeS004G024082F02AtanP2 q11EdgeS004G024082F02AtanP3 q11EdgeS004G024082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_65d030f36434a59c : q11EdgeS004G024082F02AtanP4 = N3.frac (745683566239398864962669223061884971255188852299369555045449539910680199560048125390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G024082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F02AtanP4_exact : (q11EdgeS004G024082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G024082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G024082F02AtanP4 = N3.frac (745683566239398864962669223061884971255188852299369555045449539910680199560048125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_65d030f36434a59c
  have hBridge2 : q11EdgeS004G024082F02AtanP3 = N3.frac (142697356895586125472144931982148565033468088466627316577325765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8b96af7ab2d28db5
  have hBridge3 : q11EdgeS004G024082F02AtanDown = N3.frac (-72288518035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-72288518035 : Int) * (-72288518035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225629839696520261225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F02AtanDown ^ 2) = (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) := pow_two q11EdgeS004G024082F02AtanDown
  have hBridge10 : (q11EdgeS004G024082F02AtanDown ^ 2) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142697356895586125472144931982148565033468088466627316577325765625 : Int) * (5225629839696520261225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (745683566239398864962669223061884971255188852299369555045449539910680199560048125390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F02AtanP3 * (q11EdgeS004G024082F02AtanDown ^ 2)) = N3.frac (745683566239398864962669223061884971255188852299369555045449539910680199560048125390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (745683566239398864962669223061884971255188852299369555045449539910680199560048125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (745683566239398864962669223061884971255188852299369555045449539910680199560048125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F02AtanP3 * (q11EdgeS004G024082F02AtanDown ^ 2)) = q11EdgeS004G024082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F02AtanDown ^ 2) 3 q11EdgeS004G024082F02AtanP3 q11EdgeS004G024082F02AtanP4 q11EdgeS004G024082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3a1010f1010289c0 : q11EdgeS004G024082F02AtanP5 = N3.frac (3896666294711919438519911601429899916497104064675315063273918941309140375893605192082263381230024680166015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G024082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F02AtanP5_exact : (q11EdgeS004G024082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G024082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G024082F02AtanP5 = N3.frac (3896666294711919438519911601429899916497104064675315063273918941309140375893605192082263381230024680166015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3a1010f1010289c0
  have hBridge2 : q11EdgeS004G024082F02AtanP4 = N3.frac (745683566239398864962669223061884971255188852299369555045449539910680199560048125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_65d030f36434a59c
  have hBridge3 : q11EdgeS004G024082F02AtanDown = N3.frac (-72288518035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-72288518035 : Int) * (-72288518035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225629839696520261225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F02AtanDown ^ 2) = (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) := pow_two q11EdgeS004G024082F02AtanDown
  have hBridge10 : (q11EdgeS004G024082F02AtanDown ^ 2) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (745683566239398864962669223061884971255188852299369555045449539910680199560048125390625 : Int) * (5225629839696520261225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3896666294711919438519911601429899916497104064675315063273918941309140375893605192082263381230024680166015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F02AtanP4 * (q11EdgeS004G024082F02AtanDown ^ 2)) = N3.frac (3896666294711919438519911601429899916497104064675315063273918941309140375893605192082263381230024680166015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3896666294711919438519911601429899916497104064675315063273918941309140375893605192082263381230024680166015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3896666294711919438519911601429899916497104064675315063273918941309140375893605192082263381230024680166015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F02AtanP4 * (q11EdgeS004G024082F02AtanDown ^ 2)) = q11EdgeS004G024082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F02AtanDown ^ 2) 4 q11EdgeS004G024082F02AtanP4 q11EdgeS004G024082F02AtanP5 q11EdgeS004G024082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2783e73c8a559784 : q11EdgeS004G024082F02AtanP6 = N3.frac (20362535664986281152393175023513404226422737330819680851454023592853061096439417479128010648808803883365551275782664654492431640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G024082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F02AtanP6_exact : (q11EdgeS004G024082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G024082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G024082F02AtanP6 = N3.frac (20362535664986281152393175023513404226422737330819680851454023592853061096439417479128010648808803883365551275782664654492431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2783e73c8a559784
  have hBridge2 : q11EdgeS004G024082F02AtanP5 = N3.frac (3896666294711919438519911601429899916497104064675315063273918941309140375893605192082263381230024680166015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3a1010f1010289c0
  have hBridge3 : q11EdgeS004G024082F02AtanDown = N3.frac (-72288518035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-72288518035 : Int) * (-72288518035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225629839696520261225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F02AtanDown ^ 2) = (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanDown) := pow_two q11EdgeS004G024082F02AtanDown
  have hBridge10 : (q11EdgeS004G024082F02AtanDown ^ 2) = N3.frac (5225629839696520261225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3896666294711919438519911601429899916497104064675315063273918941309140375893605192082263381230024680166015625 : Int) * (5225629839696520261225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (20362535664986281152393175023513404226422737330819680851454023592853061096439417479128010648808803883365551275782664654492431640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F02AtanP5 * (q11EdgeS004G024082F02AtanDown ^ 2)) = N3.frac (20362535664986281152393175023513404226422737330819680851454023592853061096439417479128010648808803883365551275782664654492431640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20362535664986281152393175023513404226422737330819680851454023592853061096439417479128010648808803883365551275782664654492431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (20362535664986281152393175023513404226422737330819680851454023592853061096439417479128010648808803883365551275782664654492431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F02AtanP5 * (q11EdgeS004G024082F02AtanDown ^ 2)) = q11EdgeS004G024082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F02AtanDown ^ 2) 5 q11EdgeS004G024082F02AtanP5 q11EdgeS004G024082F02AtanP6 q11EdgeS004G024082F02AtanP5_exact hBridge19
def q11EdgeS004G024082F02AtanSeries : QI := ⟨((-2030108475842334801961928363830314910766982825782954740165498853397677039983142497354099300453847243558948252129423098781903201470692489226951974272047942458815 : Rat) / (9009 * 2 ^ 520)), ((-2030108475814208929111279643643374787600278278484330725894924421085189754230097638489302245546244657248993922880286903783546251779503511760458109995341250044481 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G024082F02AtanShifted : QI := ⟨((2644176289947763607970232347654718051304165823300429854785518750731487402701961404967092998219553783405588808853260357192015402081401014919793264554525210873184656305707972149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2644176289961175069281808085754320171746068218356939008993203637154349610203506157168459238457186568098127293928188278050468872388042988661587038332771203370839322930194254283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G024082F02AtanPositive : QI := ⟨((20517196688499321860691160542111078285183364595574987548894578689518267543981195495440146709242700783388549532069664816359760343071689106745516733645843740772645596801951757877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20517196688512733322076461220177021260892639055578296305008062896423134678203877677479458122909857850743446467799002913597644658721594052186615603084644437035343855189069760971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G024082F02AtanValue : QI := ⟨((764968284093 : Rat) / 549755813888), ((382484142047 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_1d41e6cd62655132 : q11EdgeS004G024082F02AtanSeries.lo = N3.frac (-2030108475842334801961928363830314910766982825782954740165498853397677039983142497354099300453847243558948252129423098781903201470692489226951974272047942458815) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_26e4e6279a18b580 : q11EdgeS004G024082F02AtanSeries.hi = N3.frac (-2030108475814208929111279643643374787600278278484330725894924421085189754230097638489302245546244657248993922880286903783546251779503511760458109995341250044481) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F02AtanSeries_exact : atser q11EdgeS004G024082F02AtanRatio = q11EdgeS004G024082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G024082F02AtanRatio q11EdgeS004G024082F02AtanDown q11EdgeS004G024082F02AtanUp q11EdgeS004G024082F02AtanH0 q11EdgeS004G024082F02AtanP6 q11EdgeS004G024082F02AtanSeries
    q11EdgeS004G024082F02AtanDown_exact q11EdgeS004G024082F02AtanUp_exact q11EdgeS004G024082F02AtanH0_exact q11EdgeS004G024082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F02AtanDown = N3.frac (-72288518035) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G024082F02AtanUp = N3.frac (-36144259017) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G024082F02AtanH0 = N3.frac (1786927438338455247104753775527399362874557824262070258682311316763491593279076555882833785554957236713528372039888639467593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7eb2baf5f9df2d69
  have hBridge7 : q11EdgeS004G024082F02AtanP6 = N3.frac (20362535664986281152393175023513404226422737330819680851454023592853061096439417479128010648808803883365551275782664654492431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2783e73c8a559784
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-72288518035 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72288518034 rfl
  have hBridge11 : q11EdgeS004G024082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-72288518035 : Int) * (1786927438338455247104753775527399362874557824262070258682311316763491593279076555882833785554957236713528372039888639467593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-129174336353565772564372374836446750479804982721819026461193376957342259870325410398081915453996848689819659850689679653544709378539755 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanH0) = N3.frac (-129174336353565772564372374836446750479804982721819026461193376957342259870325410398081915453996848689819659850689679653544709378539755) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G024082F02AtanDown) = N3.frac (72288518035) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-72288518035) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (72288518035 : Int) * (20362535664986281152393175023513404226422737330819680851454023592853061096439417479128010648808803883365551275782664654492431640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1471977526656691503112354616098160270486005271073026260563278340465274004174917704724839433860087270789448689897132412616633188424324951171875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G024082F02AtanDown) * q11EdgeS004G024082F02AtanP6) = N3.frac (1471977526656691503112354616098160270486005271073026260563278340465274004174917704724839433860087270789448689897132412616633188424324951171875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1471977526656691503112354616098160270486005271073026260563278340465274004174917704724839433860087270789448689897132412616633188424324951171875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1471977526656691503112354616098160270486005271073026260563278340465274004174917704724839433860087270789448689897132412616633188424324951171875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G024082F02AtanDown) * q11EdgeS004G024082F02AtanP6) / (13 : Rat)) = N3.frac (1471977526656691503112354616098160270486005271073026260563278340465274004174917704724839433860087270789448689897132412616633188424324951171875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-129174336353565772564372374836446750479804982721819026461193376957342259870325410398081915453996848689819659850689679653544709378539755 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1471977526656691503112354616098160270486005271073026260563278340465274004174917704724839433860087270789448689897132412616633188424324951171875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2030108475842334801961928363830314910766982825782954740165498853397677039983142497354099300453847243558948252129423098781903201470692489226951974272047942458815 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanH0) - (((-q11EdgeS004G024082F02AtanDown) * q11EdgeS004G024082F02AtanP6) / (13 : Rat))) = N3.frac (-2030108475842334801961928363830314910766982825782954740165498853397677039983142497354099300453847243558948252129423098781903201470692489226951974272047942458815) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-129174336353565772564372374836446750479804982721819026461193376957342259870325410398081915453996848689819659850689679653544709378539755 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1471977526656691503112354616098160270486005271073026260563278340465274004174917704724839433860087270789448689897132412616633188424324951171875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2030108475842332761801076417655891597043484913732819846562193146183279899279362612484329514017908494931492922048465784606019004045168602573352818157665618240065 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanH0) + (((-q11EdgeS004G024082F02AtanDown) * q11EdgeS004G024082F02AtanP6) / (13 : Rat))) = N3.frac (-2030108475842332761801076417655891597043484913732819846562193146183279899279362612484329514017908494931492922048465784606019004045168602573352818157665618240065) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-36144259017 : Int) * 1099511627776 - (-72288518035 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G024082F02AtanUp - q11EdgeS004G024082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-2030108475842332761801076417655891597043484913732819846562193146183279899279362612484329514017908494931492922048465784606019004045168602573352818157665618240065 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2030108475814208929111279643643374787600278278484330725894924421085189754230097638489302245546244657248993922880286903783546251779503511760458109995341250044481 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanH0) + (((-q11EdgeS004G024082F02AtanDown) * q11EdgeS004G024082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G024082F02AtanUp - q11EdgeS004G024082F02AtanDown)) = N3.frac (-2030108475814208929111279643643374787600278278484330725894924421085189754230097638489302245546244657248993922880286903783546251779503511760458109995341250044481) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G024082F02AtanSeries.lo = N3.frac (-2030108475842334801961928363830314910766982825782954740165498853397677039983142497354099300453847243558948252129423098781903201470692489226951974272047942458815) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d41e6cd62655132
  have hBridge53 : q11EdgeS004G024082F02AtanSeries.hi = N3.frac (-2030108475814208929111279643643374787600278278484330725894924421085189754230097638489302245546244657248993922880286903783546251779503511760458109995341250044481) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26e4e6279a18b580
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-2030108475842334801961928363830314910766982825782954740165498853397677039983142497354099300453847243558948252129423098781903201470692489226951974272047942458815 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2030108475842334801961928363830314910766982825782954740165498853397677039983142497354099300453847243558948252129423098781903201470692489226951974272047942458815 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanH0) - (((-q11EdgeS004G024082F02AtanDown) * q11EdgeS004G024082F02AtanP6) / (13 : Rat))) = q11EdgeS004G024082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-2030108475814208929111279643643374787600278278484330725894924421085189754230097638489302245546244657248993922880286903783546251779503511760458109995341250044481 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2030108475814208929111279643643374787600278278484330725894924421085189754230097638489302245546244657248993922880286903783546251779503511760458109995341250044481 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G024082F02AtanDown * q11EdgeS004G024082F02AtanH0) + (((-q11EdgeS004G024082F02AtanDown) * q11EdgeS004G024082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G024082F02AtanUp - q11EdgeS004G024082F02AtanDown)) = q11EdgeS004G024082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_46e7f69418c9af78 : q11EdgeS004G024082F02AtanShifted.lo = N3.frac (2644176289947763607970232347654718051304165823300429854785518750731487402701961404967092998219553783405588808853260357192015402081401014919793264554525210873184656305707972149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0d77de2402c8e51 : q11EdgeS004G024082F02AtanShifted.hi = N3.frac (2644176289961175069281808085754320171746068218356939008993203637154349610203506157168459238457186568098127293928188278050468872388042988661587038332771203370839322930194254283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F02AtanShifted_exact : atanS q11EdgeS004G024082F02AtanReduced = q11EdgeS004G024082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G024082F02AtanReduced q11EdgeS004G024082F02AtanRatio q11EdgeS004G024082F02AtanIndex q11EdgeS004G024082F02AtanSeries q11EdgeS004G024082F02AtanShifted
    q11EdgeS004G024082F02AtanIndex_exact q11EdgeS004G024082F02AtanRatio_exact q11EdgeS004G024082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G024082F02AtanSeries.lo = N3.frac (-2030108475842334801961928363830314910766982825782954740165498853397677039983142497354099300453847243558948252129423098781903201470692489226951974272047942458815) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d41e6cd62655132
  have hBridge9 : q11EdgeS004G024082F02AtanSeries.hi = N3.frac (-2030108475814208929111279643643374787600278278484330725894924421085189754230097638489302245546244657248993922880286903783546251779503511760458109995341250044481) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26e4e6279a18b580
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2030108475842334801961928363830314910766982825782954740165498853397677039983142497354099300453847243558948252129423098781903201470692489226951974272047942458815 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2644176289947763607970232347654718051304165823300429854785518750731487402701961404967092998219553783405588808853260357192015402081401014919793264554525210873184656305707972149 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G024082F02AtanSeries.lo) = N3.frac (2644176289947763607970232347654718051304165823300429854785518750731487402701961404967092998219553783405588808853260357192015402081401014919793264554525210873184656305707972149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2030108475814208929111279643643374787600278278484330725894924421085189754230097638489302245546244657248993922880286903783546251779503511760458109995341250044481 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2644176289961175069281808085754320171746068218356939008993203637154349610203506157168459238457186568098127293928188278050468872388042988661587038332771203370839322930194254283 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G024082F02AtanSeries.hi) = N3.frac (2644176289961175069281808085754320171746068218356939008993203637154349610203506157168459238457186568098127293928188278050468872388042988661587038332771203370839322930194254283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G024082F02AtanShifted.lo = N3.frac (2644176289947763607970232347654718051304165823300429854785518750731487402701961404967092998219553783405588808853260357192015402081401014919793264554525210873184656305707972149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46e7f69418c9af78
  have hBridge21 : q11EdgeS004G024082F02AtanShifted.hi = N3.frac (2644176289961175069281808085754320171746068218356939008993203637154349610203506157168459238457186568098127293928188278050468872388042988661587038332771203370839322930194254283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0d77de2402c8e51
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2644176289947763607970232347654718051304165823300429854785518750731487402701961404967092998219553783405588808853260357192015402081401014919793264554525210873184656305707972149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2644176289947763607970232347654718051304165823300429854785518750731487402701961404967092998219553783405588808853260357192015402081401014919793264554525210873184656305707972149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G024082F02AtanSeries.lo) = q11EdgeS004G024082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2644176289961175069281808085754320171746068218356939008993203637154349610203506157168459238457186568098127293928188278050468872388042988661587038332771203370839322930194254283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2644176289961175069281808085754320171746068218356939008993203637154349610203506157168459238457186568098127293928188278050468872388042988661587038332771203370839322930194254283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G024082F02AtanSeries.hi) = q11EdgeS004G024082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G024082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e2df0f2b42f04cd5 : q11EdgeS004G024082F02AtanPositive.lo = N3.frac (20517196688499321860691160542111078285183364595574987548894578689518267543981195495440146709242700783388549532069664816359760343071689106745516733645843740772645596801951757877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c110e3995eba9c8 : q11EdgeS004G024082F02AtanPositive.hi = N3.frac (20517196688512733322076461220177021260892639055578296305008062896423134678203877677479458122909857850743446467799002913597644658721594052186615603084644437035343855189069760971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F02AtanPositive_exact : atanP q11EdgeS004G024082F02AtanMagnitude = q11EdgeS004G024082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G024082F02AtanMagnitude q11EdgeS004G024082F02AtanReduced q11EdgeS004G024082F02AtanShifted q11EdgeS004G024082F02AtanPositive
    q11EdgeS004G024082F02AtanReduced_exact q11EdgeS004G024082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F02AtanMagnitude = N3.frac (26618567944433760397949) (4825266453950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt7 : (1 : Int) * 4825266453950000000000 < (26618567944433760397949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21793301490483760397948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G024082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G024082F02AtanShifted.lo = N3.frac (2644176289947763607970232347654718051304165823300429854785518750731487402701961404967092998219553783405588808853260357192015402081401014919793264554525210873184656305707972149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46e7f69418c9af78
  have hBridge24 : q11EdgeS004G024082F02AtanShifted.hi = N3.frac (2644176289961175069281808085754320171746068218356939008993203637154349610203506157168459238457186568098127293928188278050468872388042988661587038332771203370839322930194254283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0d77de2402c8e51
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2644176289961175069281808085754320171746068218356939008993203637154349610203506157168459238457186568098127293928188278050468872388042988661587038332771203370839322930194254283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20517196688499321860691160542111078285183364595574987548894578689518267543981195495440146709242700783388549532069664816359760343071689106745516733645843740772645596801951757877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082F02AtanShifted.hi) = N3.frac (20517196688499321860691160542111078285183364595574987548894578689518267543981195495440146709242700783388549532069664816359760343071689106745516733645843740772645596801951757877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2644176289947763607970232347654718051304165823300429854785518750731487402701961404967092998219553783405588808853260357192015402081401014919793264554525210873184656305707972149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20517196688512733322076461220177021260892639055578296305008062896423134678203877677479458122909857850743446467799002913597644658721594052186615603084644437035343855189069760971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082F02AtanShifted.lo) = N3.frac (20517196688512733322076461220177021260892639055578296305008062896423134678203877677479458122909857850743446467799002913597644658721594052186615603084644437035343855189069760971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G024082F02AtanPositive.lo = N3.frac (20517196688499321860691160542111078285183364595574987548894578689518267543981195495440146709242700783388549532069664816359760343071689106745516733645843740772645596801951757877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2df0f2b42f04cd5
  have hBridge46 : q11EdgeS004G024082F02AtanPositive.hi = N3.frac (20517196688512733322076461220177021260892639055578296305008062896423134678203877677479458122909857850743446467799002913597644658721594052186615603084644437035343855189069760971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c110e3995eba9c8
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20517196688499321860691160542111078285183364595574987548894578689518267543981195495440146709242700783388549532069664816359760343071689106745516733645843740772645596801951757877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20517196688499321860691160542111078285183364595574987548894578689518267543981195495440146709242700783388549532069664816359760343071689106745516733645843740772645596801951757877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082F02AtanShifted.hi) = q11EdgeS004G024082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20517196688512733322076461220177021260892639055578296305008062896423134678203877677479458122909857850743446467799002913597644658721594052186615603084644437035343855189069760971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20517196688512733322076461220177021260892639055578296305008062896423134678203877677479458122909857850743446467799002913597644658721594052186615603084644437035343855189069760971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082F02AtanShifted.lo) = q11EdgeS004G024082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G024082F02AtanValue_exact : atanI q11EdgeS004G024082F02AtanArgument = q11EdgeS004G024082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G024082F02AtanArgument q11EdgeS004G024082F02AtanMagnitude q11EdgeS004G024082F02AtanPositive q11EdgeS004G024082F02AtanValue
    q11EdgeS004G024082F02AtanMagnitude_exact q11EdgeS004G024082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F02AtanArgument = N3.frac (26618567944433760397949) (4825266453950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt7 : (0 : Int) * 4825266453950000000000 ≤ (26618567944433760397949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26618567944433760397949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G024082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082F02AtanPositive.lo = N3.frac (20517196688499321860691160542111078285183364595574987548894578689518267543981195495440146709242700783388549532069664816359760343071689106745516733645843740772645596801951757877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2df0f2b42f04cd5
  have hBridge10 : q11EdgeS004G024082F02AtanPositive.hi = N3.frac (20517196688512733322076461220177021260892639055578296305008062896423134678203877677479458122909857850743446467799002913597644658721594052186615603084644437035343855189069760971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c110e3995eba9c8
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1529936568186 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20517196688499321860691160542111078285183364595574987548894578689518267543981195495440146709242700783388549532069664816359760343071689106745516733645843740772645596801951757877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7765705783211335368916360018608423227263095259728837786311904812439301325453022818825495401777252208586261073860454457704244137441315198797502248759464361672957197164899991552 rfl
  have hInt13 : (20517196688499321860691160542111078285183364595574987548894578689518267543981195495440146709242700783388549532069664816359760343071689106745516733645843740772645596801951757877 : Int) * 1099511627776 < ((1529936568186 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6979282210056835684558052970751497153896768836672147557915581155149733360451833713646194729104783067299907994792139882156774994669625554211216103766879830327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G024082F02AtanPositive.lo) = N3.frac (1529936568186) 1099511627776 := root129_rdn_cert (1529936568186 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1529936568188 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20517196688512733322076461220177021260892639055578296305008062896423134678203877677479458122909857850743446467799002913597644658721594052186615603084644437035343855189069760971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7766775528550080774923447719746092504284647943578664158923260371035829074303009949705365868540417421179077058284613512450002906945462712597837057274641958813317128443444330495 rfl
  have hInt17 : (20517196688512733322076461220177021260892639055578296305008062896423134678203877677479458122909857850743446467799002913597644658721594052186615603084644437035343855189069760971 : Int) * 1099511627776 ≤ (1529936568188 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6978212464718090278550965269613827876875216152822321185304225596553205611601846582766324262341617854707092010367980827411016225165478040410881295251702233186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G024082F02AtanPositive.hi) = N3.frac (1529936568188) 1099511627776 := root129_rup_cert (1529936568188 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G024082F02AtanValue.lo = N3.frac (764968284093) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G024082F02AtanValue.hi = N3.frac (382484142047) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1529936568186 : Int) * 549755813888 = (764968284093 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G024082F02AtanPositive.lo) = q11EdgeS004G024082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1529936568188 : Int) * 274877906944 = (382484142047 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G024082F02AtanPositive.hi) = q11EdgeS004G024082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G024082F02 : EV := ⟨⟨((3862740828667 : Rat) / 1099511627776), ((965685207185 : Rat) / 274877906944)⟩, ⟨((3353208327779 : Rat) / 2199023255552), ((1676604163905 : Rat) / 1099511627776)⟩, ⟨((764968284093 : Rat) / 549755813888), ((382484142047 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G024082F02AtU_exact : edge q11EdgeS004G024082F02U q11EdgeS004G024082Y = q11EdgeS004G024082F02 := by
  refine q11Edge082_exact q11EdgeS004G024082F02U q11EdgeS004G024082Y q11EdgeS004G024082F02LogArgument q11EdgeS004G024082F02AtanArgument q11EdgeS004G024082F02LogValue q11EdgeS004G024082F02AtanValue q11EdgeS004G024082F02
    q11EdgeS004G024082F02LogArgument_exact q11EdgeS004G024082F02AtanArgument_exact q11EdgeS004G024082F02LogValue_exact q11EdgeS004G024082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F02U = N3.frac (26618567944433760397949) (5887976825446319005000) := rfl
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
  have hInt18 : (0 : Int) * 5887976825446319005000 ≤ (26618567944433760397949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26618567944433760397949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G024082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1177595365089263801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1177595365089263800 rfl
  have hInt22 : (0 : Int) * 1177595365089263801 ≤ (965053290790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 965053290790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G024082F02LogValue.lo = N3.frac (3353208327779) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G024082F02LogValue.hi = N3.frac (1676604163905) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3353208327779 : Int) * (2199023255552 : Int) = (3353208327779 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F02LogValue.lo) = N3.frac (3353208327779) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1676604163905 : Int) * (1099511627776 : Int) = (1676604163905 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F02LogValue.hi) = N3.frac (1676604163905) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G024082F02AtanValue.lo = N3.frac (764968284093) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G024082F02AtanValue.hi = N3.frac (382484142047) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3353208327779 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1154185072227 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F02LogValue.lo) - (1 : Rat)) = N3.frac (1154185072227) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (26618567944433760397949 : Int) * (1154185072227 : Int) * (12947797967307694453789829365760000 : Int) = (30722753765525586667523978827662423 : Int) * 5887976825446319005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F02LogValue.lo) - (1 : Rat))) = N3.frac (30722753765525586667523978827662423) (12947797967307694453789829365760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5057733580979568146011652096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (965053290790000000 : Int) * (764968284093 : Int) * (5057733580979568146011652096 : Int) = (5767462186827572346902109375 : Int) * 1177595365089263801 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G024082Y * q11EdgeS004G024082F02AtanValue.lo) = N3.frac (5767462186827572346902109375) (5057733580979568146011652096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5057733580979568146011652096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((30722753765525586667523978827662423 : Int) * 5057733580979568146011652096 + (5767462186827572346902109375 : Int) * 12947797967307694453789829365760000) * (12947797967307694453789829365760000 : Int) = (45487456963804171875593378827662423 : Int) * 12947797967307694453789829365760000 * 5057733580979568146011652096 := rfl
  have hBridge57 : ((q11EdgeS004G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F02AtanValue.lo)) = N3.frac (45487456963804171875593378827662423) (12947797967307694453789829365760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1676604163905 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (577092536129 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F02LogValue.hi) - (1 : Rat)) = N3.frac (577092536129) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6473898983653847226894914682880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (26618567944433760397949 : Int) * (577092536129 : Int) * (6473898983653847226894914682880000 : Int) = (15361376883175381136900712699999421 : Int) * 5887976825446319005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F02LogValue.hi) - (1 : Rat))) = N3.frac (15361376883175381136900712699999421) (6473898983653847226894914682880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2528866790489784073005826048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (965053290790000000 : Int) * (382484142047 : Int) * (2528866790489784073005826048 : Int) = (2883731093417555912868203125 : Int) * 1177595365089263801 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G024082Y * q11EdgeS004G024082F02AtanValue.hi) = N3.frac (2883731093417555912868203125) (2528866790489784073005826048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6473898983653847226894914682880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2528866790489784073005826048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6473898983653847226894914682880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15361376883175381136900712699999421 : Int) * 2528866790489784073005826048 + (2883731093417555912868203125 : Int) * 6473898983653847226894914682880000) * (6473898983653847226894914682880000 : Int) = (22743728482324324273843312699999421 : Int) * 6473898983653847226894914682880000 * 2528866790489784073005826048 := rfl
  have hBridge77 : ((q11EdgeS004G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F02AtanValue.hi)) = N3.frac (22743728482324324273843312699999421) (6473898983653847226894914682880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12947797967307694453789829365760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3862740828667 : Int) * 12947797967307694453789829365760000 ≤ (45487456963804171875593378827662423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12049882835989497738611853516341248 rfl
  have hInt80 : (45487456963804171875593378827662423 : Int) * 1099511627776 < ((3862740828667 : Int)+1) * 12947797967307694453789829365760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 897915131318196715177975849418751 rfl
  have hBridge81 : (rdn ((q11EdgeS004G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F02AtanValue.lo))) = N3.frac (3862740828667) 1099511627776 := root129_rdn_cert (3862740828667 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6473898983653847226894914682880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3862740828740 : Int)-1) * 6473898983653847226894914682880000 < (22743728482324324273843312699999421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4160174770970214535946362679197695 rfl
  have hInt84 : (22743728482324324273843312699999421 : Int) * 1099511627776 ≤ (3862740828740 : Int) * 6473898983653847226894914682880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2313724212683632690948552003682304 rfl
  have hBridge85 : (rup ((q11EdgeS004G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F02AtanValue.hi))) = N3.frac (3862740828740) 1099511627776 := root129_rup_cert (3862740828740 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G024082F02.g.lo = N3.frac (3862740828667) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3862740828667 : Int) * 1099511627776 = (3862740828667 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F02AtanValue.lo))) = q11EdgeS004G024082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G024082F02.g.hi = N3.frac (965685207185) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3862740828740 : Int) * 274877906944 = (965685207185 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F02AtanValue.hi))) = q11EdgeS004G024082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G024082F02.l.lo = N3.frac (3353208327779) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3353208327779 : Int) * 2199023255552 = (3353208327779 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F02LogValue.lo) = q11EdgeS004G024082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G024082F02.l.hi = N3.frac (1676604163905) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1676604163905 : Int) * 1099511627776 = (1676604163905 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F02LogValue.hi) = q11EdgeS004G024082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G024082F02.a.lo = N3.frac (764968284093) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (764968284093 : Int) * 549755813888 = (764968284093 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G024082F02AtanValue.lo = q11EdgeS004G024082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G024082F02.a.hi = N3.frac (382484142047) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (382484142047 : Int) * 274877906944 = (382484142047 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G024082F02AtanValue.hi = q11EdgeS004G024082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G024082F02_exact : edge (q11EdgeS004G024082X + frequencyEdge 2) q11EdgeS004G024082Y = q11EdgeS004G024082F02 := by
  rw [q11EdgeS004G024082F02U_exact]
  exact q11EdgeS004G024082F02AtU_exact

end Li2Lean.P0.Q11Data
end
