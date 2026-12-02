/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G035.Coordinates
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
def q11EdgeS002G035082F03U : Rat := ((29664132308241135020301 : Rat) / 5039444834987502245000)
def q11EdgeS002G035082F03LogArgument : Rat := ((880995008896625331771682906067431563682130601 : Rat) / 25396004244882213731232465343880040025000000)
def q11EdgeS002G035082F03AtanArgument : Rat := ((9888044102747045006767 : Rat) / 338995787550000000000)
theorem q11EdgeS002G035082F03U_exact : q11EdgeS002G035082X + frequencyEdge 3 = q11EdgeS002G035082F03U := by
  have hBridge1 : q11EdgeS002G035082X = N3.frac (12026075385784877162801) (5039444834987502245000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026075385784877162801 : Int) * 2 + (7 : Int) * 5039444834987502245000) * (5039444834987502245000 : Int) = (29664132308241135020301 : Int) * 5039444834987502245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G035082X + frequencyEdge 3) = N3.frac (29664132308241135020301) (5039444834987502245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G035082F03U = N3.frac (29664132308241135020301) (5039444834987502245000) := rfl
  have hInt9 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29664132308241135020301 : Int) * 5039444834987502245000 = (29664132308241135020301 : Int) * 5039444834987502245000 := rfl
  have hBridge12 : (q11EdgeS002G035082X + frequencyEdge 3) = q11EdgeS002G035082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G035082F03LogArgument_exact : q11EdgeS002G035082F03U ^ 2 + q11EdgeS002G035082Y ^ 2 = q11EdgeS002G035082F03LogArgument := by
  have hBridge1 : q11EdgeS002G035082F03U = N3.frac (29664132308241135020301) (5039444834987502245000) := rfl
  have hInt2 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29664132308241135020301 : Int) * (29664132308241135020301 : Int) * (25396004244882213731232465343880040025000000 : Int) = (879960745600835529156660406067431563682130601 : Int) * 5039444834987502245000 * 5039444834987502245000 := rfl
  have hBridge6 : (q11EdgeS002G035082F03U * q11EdgeS002G035082F03U) = N3.frac (879960745600835529156660406067431563682130601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F03U ^ 2) = (q11EdgeS002G035082F03U * q11EdgeS002G035082F03U) := pow_two q11EdgeS002G035082F03U
  have hBridge8 : (q11EdgeS002G035082F03U ^ 2) = N3.frac (879960745600835529156660406067431563682130601) (25396004244882213731232465343880040025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt10 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1015840169795288549249298613755201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (203397472530000000 : Int) * (203397472530000000 : Int) * (1015840169795288549249298613755201601 : Int) = (41370531831592104600900000000000000 : Int) * 1007888966997500449 * 1007888966997500449 := rfl
  have hBridge14 : (q11EdgeS002G035082Y * q11EdgeS002G035082Y) = N3.frac (41370531831592104600900000000000000) (1015840169795288549249298613755201601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G035082Y ^ 2) = (q11EdgeS002G035082Y * q11EdgeS002G035082Y) := pow_two q11EdgeS002G035082Y
  have hBridge16 : (q11EdgeS002G035082Y ^ 2) = N3.frac (41370531831592104600900000000000000) (1015840169795288549249298613755201601) := hBridge15.trans hBridge14
  have hInt17 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1015840169795288549249298613755201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((879960745600835529156660406067431563682130601 : Int) * 1015840169795288549249298613755201601 + (41370531831592104600900000000000000 : Int) * 25396004244882213731232465343880040025000000) * (25396004244882213731232465343880040025000000 : Int) = (880995008896625331771682906067431563682130601 : Int) * 25396004244882213731232465343880040025000000 * 1015840169795288549249298613755201601 := rfl
  have hBridge21 : ((q11EdgeS002G035082F03U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = N3.frac (880995008896625331771682906067431563682130601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G035082F03LogArgument = N3.frac (880995008896625331771682906067431563682130601) (25396004244882213731232465343880040025000000) := rfl
  have hInt23 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (880995008896625331771682906067431563682130601 : Int) * 25396004244882213731232465343880040025000000 = (880995008896625331771682906067431563682130601 : Int) * 25396004244882213731232465343880040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G035082F03U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = q11EdgeS002G035082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G035082F03AtanArgument_exact : q11EdgeS002G035082F03U / q11EdgeS002G035082Y = q11EdgeS002G035082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G035082F03U = N3.frac (29664132308241135020301) (5039444834987502245000) := rfl
  have hBridge2 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (338995787550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (203397472530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29664132308241135020301 : Int) * 1007888966997500449 * (338995787550000000000 : Int) = (9888044102747045006767 : Int) * 5039444834987502245000 * (203397472530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G035082F03U / q11EdgeS002G035082Y) = N3.frac (9888044102747045006767) (338995787550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G035082F03AtanArgument = N3.frac (9888044102747045006767) (338995787550000000000) := rfl
  have hInt10 : (338995787550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (338995787550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9888044102747045006767 : Int) * 338995787550000000000 = (9888044102747045006767 : Int) * 338995787550000000000 := rfl
  have hBridge13 : (q11EdgeS002G035082F03U / q11EdgeS002G035082Y) = q11EdgeS002G035082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G035082F03LogK : Int := 5
def q11EdgeS002G035082F03LogDown : Rat := ((595974817875 : Rat) / 549755813888)
def q11EdgeS002G035082F03LogUp : Rat := ((1191949635751 : Rat) / 1099511627776)
def q11EdgeS002G035082F03LogY : Rat := ((46219003987 : Rat) / 1145730631763)
theorem q11EdgeS002G035082F03LogK_exact : logRed q11EdgeS002G035082F03LogArgument = q11EdgeS002G035082F03LogK := by
  have hBridge1 : q11EdgeS002G035082F03LogArgument = N3.frac (880995008896625331771682906067431563682130601) (25396004244882213731232465343880040025000000) := rfl
  have hInt2 : (25396004244882213731232465343880040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4534778223043264746066870584632128058229401 : Int) * 880995008896625331771682906067431563682130601 + (-157312817498024997981601614675572127087402692 : Int) * 25396004244882213731232465343880040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G035082F03LogArgument.num = (880995008896625331771682906067431563682130601 : Int) ∧ q11EdgeS002G035082F03LogArgument.den = (25396004244882213731232465343880040025000000 : Nat) := N3.canonical hInt2 (4534778223043264746066870584632128058229401) (-157312817498024997981601614675572127087402692) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 880995008896625331771682906067431563682130601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (880995008896625331771682906067431563682130601 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 880995008896625331771682906067431563682130601 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25396004244882213731232465343880040025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25396004244882213731232465343880040025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25396004244882213731232465343880040025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (812672135836230839399438891004161280800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (880995008896625331771682906067431563682130601 : Int) * 1 * (812672135836230839399438891004161280800000000 : Int) = (880995008896625331771682906067431563682130601 : Int) * 25396004244882213731232465343880040025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G035082F03LogArgument / pow2z (5 : Int)) = N3.frac (880995008896625331771682906067431563682130601) (812672135836230839399438891004161280800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (812672135836230839399438891004161280800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 812672135836230839399438891004161280799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (880995008896625331771682906067431563682130601 : Int) * 3 ≤ (4 : Int) * 812672135836230839399438891004161280800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 607703516655047362282706845814350432153608197 rfl
  have hBridge42 : (q11EdgeS002G035082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (812672135836230839399438891004161280800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 812672135836230839399438891004161280799999999 rfl
  have hInt45 : (2 : Int) * 812672135836230839399438891004161280800000000 ≤ (880995008896625331771682906067431563682130601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017640755017414316516170936193972129446391803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G035082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G035082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G035082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 880995008896625331771682906067431563682130601 : Int) - (Nat.log2 25396004244882213731232465343880040025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G035082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G035082F03LogDown_exact : rdn (q11EdgeS002G035082F03LogArgument / pow2z q11EdgeS002G035082F03LogK) = q11EdgeS002G035082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G035082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G035082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F03LogArgument = N3.frac (880995008896625331771682906067431563682130601) (25396004244882213731232465343880040025000000) := rfl
  have hInt10 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (812672135836230839399438891004161280800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (880995008896625331771682906067431563682130601 : Int) * 1 * (812672135836230839399438891004161280800000000 : Int) = (880995008896625331771682906067431563682130601 : Int) * 25396004244882213731232465343880040025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F03LogArgument / pow2z q11EdgeS002G035082F03LogK) = N3.frac (880995008896625331771682906067431563682130601) (812672135836230839399438891004161280800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (812672135836230839399438891004161280800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1191949635750 : Int) * 812672135836230839399438891004161280800000000 ≤ (880995008896625331771682906067431563682130601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 290249574401187146321795019806952749331173376 rfl
  have hInt18 : (880995008896625331771682906067431563682130601 : Int) * 1099511627776 < ((1191949635750 : Int)+1) * 812672135836230839399438891004161280800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522422561435043693077643871197208531468826623 rfl
  have hBridge19 : (rdn (q11EdgeS002G035082F03LogArgument / pow2z q11EdgeS002G035082F03LogK)) = N3.frac (1191949635750) 1099511627776 := root129_rdn_cert (1191949635750 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082F03LogDown = N3.frac (595974817875) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1191949635750 : Int) * 549755813888 = (595974817875 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G035082F03LogArgument / pow2z q11EdgeS002G035082F03LogK)) = q11EdgeS002G035082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082F03LogUp_exact : rup (q11EdgeS002G035082F03LogArgument / pow2z q11EdgeS002G035082F03LogK) = q11EdgeS002G035082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G035082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G035082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F03LogArgument = N3.frac (880995008896625331771682906067431563682130601) (25396004244882213731232465343880040025000000) := rfl
  have hInt10 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (812672135836230839399438891004161280800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (880995008896625331771682906067431563682130601 : Int) * 1 * (812672135836230839399438891004161280800000000 : Int) = (880995008896625331771682906067431563682130601 : Int) * 25396004244882213731232465343880040025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F03LogArgument / pow2z q11EdgeS002G035082F03LogK) = N3.frac (880995008896625331771682906067431563682130601) (812672135836230839399438891004161280800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (812672135836230839399438891004161280800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1191949635751 : Int)-1) * 812672135836230839399438891004161280800000000 < (880995008896625331771682906067431563682130601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290249574401187146321795019806952749331173375 rfl
  have hInt18 : (880995008896625331771682906067431563682130601 : Int) * 1099511627776 ≤ (1191949635751 : Int) * 812672135836230839399438891004161280800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 522422561435043693077643871197208531468826624 rfl
  have hBridge19 : (rup (q11EdgeS002G035082F03LogArgument / pow2z q11EdgeS002G035082F03LogK)) = N3.frac (1191949635751) 1099511627776 := root129_rup_cert (1191949635751 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082F03LogUp = N3.frac (1191949635751) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1191949635751 : Int) * 1099511627776 = (1191949635751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G035082F03LogArgument / pow2z q11EdgeS002G035082F03LogK)) = q11EdgeS002G035082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082F03LogY_exact : logCoordinate q11EdgeS002G035082F03LogDown = q11EdgeS002G035082F03LogY := by
  have hBridge1 : q11EdgeS002G035082F03LogDown = N3.frac (595974817875) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((595974817875 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (46219003987 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G035082F03LogDown - (1 : Rat)) = N3.frac (46219003987) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((595974817875 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1145730631763 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G035082F03LogDown + (1 : Rat)) = N3.frac (1145730631763) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46219003987 : Int) * 549755813888 * (1145730631763 : Int) = (46219003987 : Int) * 549755813888 * (1145730631763 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G035082F03LogDown - (1 : Rat)) / (q11EdgeS002G035082F03LogDown + (1 : Rat))) = N3.frac (46219003987) (1145730631763) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G035082F03LogDown = ((q11EdgeS002G035082F03LogDown - (1 : Rat)) / (q11EdgeS002G035082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G035082F03LogDown = N3.frac (46219003987) (1145730631763) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G035082F03LogY = N3.frac (46219003987) (1145730631763) := rfl
  have hInt23 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46219003987 : Int) * 1145730631763 = (46219003987 : Int) * 1145730631763 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G035082F03LogDown = q11EdgeS002G035082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G035082F03LogH0 : Rat := ((13513387462284688130038456058104190178138370739180313829397092793291484093016538678676924905158195128673111512934331961561292 : Rat) / 13506054023442195474649457256850308357581433493538033493051570137977893210085093243876062649279172731143684187986392640856785)
def q11EdgeS002G035082F03LogH1 : Rat := ((3432942347596100586141797868601156101875285410019429324617429551128180068303918620067608705385864003 : Rat) / 10288769405694870596899821959808430679419108994738689748954762141779327475642630585561651442324068265)
def q11EdgeS002G035082F03LogH2 : Rat := ((1569399615304138182071314751811214995640120137577646614552414375181003447392 : Rat) / 7837875940657853196363898220470114336879794829906397507621900472873423253185)
def q11EdgeS002G035082F03LogH3 : Rat := ((170810814280501288374793930739013820542572132698079 : Rat) / 1194162233379246115207902286643980222955842453984773)
def q11EdgeS002G035082F03LogH4 : Rat := ((14458911253126427046435380 : Rat) / 129957169375444267344328731)
def q11EdgeS002G035082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082F03LogP1 : Rat := ((2136196329550321896169 : Rat) / 1312698680560043104488169)
def q11EdgeS002G035082F03LogP2 : Rat := ((4563334758384267470031928116605043616876561 : Rat) / 1723177825944078088323091322718586180311460972561)
def q11EdgeS002G035082F03LogP3 : Rat := ((9748178961369877177924257900329613181357784592453028018731794809 : Rat) / 2262013258487114919585540611968286965910474698385684706384386860858130809)
def q11EdgeS002G035082F03LogP4 : Rat := ((20824024117078000768878503377047283763178082018038032057476806572901222730937511186721 : Rat) / 2969341819825359479624768242368955463035817891699477561025905380022893932364395551388643994898721)
def q11EdgeS002G035082F03LogP5 : Rat := ((44484203885369407887116787799867368336361855333116923901353563066702507464377909550297969402534950133571849 : Rat) / 3897851089016506630490463854790853782851784558019634485729168870989290969721527631710263390845360095568162824815697731849)
def q11EdgeS002G035082F03LogP6 : Rat := ((95026993062894297369127418157811553495402448407808052183687610256537248513051239184063890499565836370087621284343440766479346481 : Rat) / 5116703981571495376781474403622224881759318497844609299632715820681826935202309993753574429497801442087969411325956800357782323017927965354994481)
theorem q11EdgeS002G035082F03LogH6_exact : hsum (q11EdgeS002G035082F03LogY ^ 2) 6 0 = q11EdgeS002G035082F03LogH6 := by
  have hBridge1 : q11EdgeS002G035082F03LogY = N3.frac (46219003987) (1145730631763) := rfl
  have hInt2 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46219003987 : Int) * (46219003987 : Int) * (1312698680560043104488169 : Int) = (2136196329550321896169 : Int) * 1145730631763 * 1145730631763 := rfl
  have hBridge6 : (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) = N3.frac (2136196329550321896169) (1312698680560043104488169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F03LogY ^ 2) = (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) := pow_two q11EdgeS002G035082F03LogY
  have hBridge8 : (q11EdgeS002G035082F03LogY ^ 2) = N3.frac (2136196329550321896169) (1312698680560043104488169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G035082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G035082F03LogH5_exact : hsum (q11EdgeS002G035082F03LogY ^ 2) 5 1 = q11EdgeS002G035082F03LogH5 := by
  have hBridge1 : q11EdgeS002G035082F03LogY = N3.frac (46219003987) (1145730631763) := rfl
  have hInt2 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46219003987 : Int) * (46219003987 : Int) * (1312698680560043104488169 : Int) = (2136196329550321896169 : Int) * 1145730631763 * 1145730631763 := rfl
  have hBridge6 : (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) = N3.frac (2136196329550321896169) (1312698680560043104488169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F03LogY ^ 2) = (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) := pow_two q11EdgeS002G035082F03LogY
  have hBridge8 : (q11EdgeS002G035082F03LogY ^ 2) = N3.frac (2136196329550321896169) (1312698680560043104488169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2136196329550321896169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1312698680560043104488169 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G035082F03LogY ^ 2) * q11EdgeS002G035082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082F03LogY ^ 2) * q11EdgeS002G035082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082F03LogY ^ 2) * q11EdgeS002G035082F03LogH6)) = q11EdgeS002G035082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F03LogY ^ 2) 5 0 q11EdgeS002G035082F03LogH6 q11EdgeS002G035082F03LogH5 q11EdgeS002G035082F03LogH6_exact hBridge32
theorem q11EdgeS002G035082F03LogH4_exact : hsum (q11EdgeS002G035082F03LogY ^ 2) 4 2 = q11EdgeS002G035082F03LogH4 := by
  have hBridge1 : q11EdgeS002G035082F03LogY = N3.frac (46219003987) (1145730631763) := rfl
  have hInt2 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46219003987 : Int) * (46219003987 : Int) * (1312698680560043104488169 : Int) = (2136196329550321896169 : Int) * 1145730631763 * 1145730631763 := rfl
  have hBridge6 : (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) = N3.frac (2136196329550321896169) (1312698680560043104488169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F03LogY ^ 2) = (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) := pow_two q11EdgeS002G035082F03LogY
  have hBridge8 : (q11EdgeS002G035082F03LogY ^ 2) = N3.frac (2136196329550321896169) (1312698680560043104488169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F03LogH4 = N3.frac (14458911253126427046435380) (129957169375444267344328731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14439685486160474149369859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2136196329550321896169 : Int) * (1 : Int) * (14439685486160474149369859 : Int) = (2136196329550321896169 : Int) * 1312698680560043104488169 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G035082F03LogY ^ 2) * q11EdgeS002G035082F03LogH5) = N3.frac (2136196329550321896169) (14439685486160474149369859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14439685486160474149369859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (129957169375444267344328731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14439685486160474149369859 + (2136196329550321896169 : Int) * 9) * (129957169375444267344328731 : Int) = (14458911253126427046435380 : Int) * 9 * 14439685486160474149369859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082F03LogY ^ 2) * q11EdgeS002G035082F03LogH5)) = N3.frac (14458911253126427046435380) (129957169375444267344328731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129957169375444267344328731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129957169375444267344328731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14458911253126427046435380 : Int) * 129957169375444267344328731 = (14458911253126427046435380 : Int) * 129957169375444267344328731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082F03LogY ^ 2) * q11EdgeS002G035082F03LogH5)) = q11EdgeS002G035082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F03LogY ^ 2) 4 1 q11EdgeS002G035082F03LogH5 q11EdgeS002G035082F03LogH4 q11EdgeS002G035082F03LogH5_exact hBridge32
theorem q11EdgeS002G035082F03LogH3_exact : hsum (q11EdgeS002G035082F03LogY ^ 2) 3 3 = q11EdgeS002G035082F03LogH3 := by
  have hBridge1 : q11EdgeS002G035082F03LogY = N3.frac (46219003987) (1145730631763) := rfl
  have hInt2 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46219003987 : Int) * (46219003987 : Int) * (1312698680560043104488169 : Int) = (2136196329550321896169 : Int) * 1145730631763 * 1145730631763 := rfl
  have hBridge6 : (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) = N3.frac (2136196329550321896169) (1312698680560043104488169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F03LogY ^ 2) = (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) := pow_two q11EdgeS002G035082F03LogY
  have hBridge8 : (q11EdgeS002G035082F03LogY ^ 2) = N3.frac (2136196329550321896169) (1312698680560043104488169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F03LogH3 = N3.frac (170810814280501288374793930739013820542572132698079) (1194162233379246115207902286643980222955842453984773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F03LogH4 = N3.frac (14458911253126427046435380) (129957169375444267344328731) := rfl
  have hInt19 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (129957169375444267344328731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (170594604768463730743986040949140031850834636283539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2136196329550321896169 : Int) * (14458911253126427046435380 : Int) * (170594604768463730743986040949140031850834636283539 : Int) = (30887073148222518686841398553398384533928059220 : Int) * 1312698680560043104488169 * 129957169375444267344328731 := rfl
  have hBridge23 : ((q11EdgeS002G035082F03LogY ^ 2) * q11EdgeS002G035082F03LogH4) = N3.frac (30887073148222518686841398553398384533928059220) (170594604768463730743986040949140031850834636283539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (170594604768463730743986040949140031850834636283539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1194162233379246115207902286643980222955842453984773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 170594604768463730743986040949140031850834636283539 + (30887073148222518686841398553398384533928059220 : Int) * 7) * (1194162233379246115207902286643980222955842453984773 : Int) = (170810814280501288374793930739013820542572132698079 : Int) * 7 * 170594604768463730743986040949140031850834636283539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082F03LogY ^ 2) * q11EdgeS002G035082F03LogH4)) = N3.frac (170810814280501288374793930739013820542572132698079) (1194162233379246115207902286643980222955842453984773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1194162233379246115207902286643980222955842453984773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1194162233379246115207902286643980222955842453984773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170810814280501288374793930739013820542572132698079 : Int) * 1194162233379246115207902286643980222955842453984773 = (170810814280501288374793930739013820542572132698079 : Int) * 1194162233379246115207902286643980222955842453984773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082F03LogY ^ 2) * q11EdgeS002G035082F03LogH4)) = q11EdgeS002G035082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F03LogY ^ 2) 3 2 q11EdgeS002G035082F03LogH4 q11EdgeS002G035082F03LogH3 q11EdgeS002G035082F03LogH4_exact hBridge32
theorem q11EdgeS002G035082F03LogH2_exact : hsum (q11EdgeS002G035082F03LogY ^ 2) 2 4 = q11EdgeS002G035082F03LogH2 := by
  have hBridge1 : q11EdgeS002G035082F03LogY = N3.frac (46219003987) (1145730631763) := rfl
  have hInt2 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46219003987 : Int) * (46219003987 : Int) * (1312698680560043104488169 : Int) = (2136196329550321896169 : Int) * 1145730631763 * 1145730631763 := rfl
  have hBridge6 : (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) = N3.frac (2136196329550321896169) (1312698680560043104488169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F03LogY ^ 2) = (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) := pow_two q11EdgeS002G035082F03LogY
  have hBridge8 : (q11EdgeS002G035082F03LogY ^ 2) = N3.frac (2136196329550321896169) (1312698680560043104488169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F03LogH2 = N3.frac (1569399615304138182071314751811214995640120137577646614552414375181003447392) (7837875940657853196363898220470114336879794829906397507621900472873423253185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F03LogH3 = N3.frac (170810814280501288374793930739013820542572132698079) (1194162233379246115207902286643980222955842453984773) := rfl
  have hInt19 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1194162233379246115207902286643980222955842453984773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1567575188131570639272779644094022867375958965981279501524380094574684650637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2136196329550321896169 : Int) * (170810814280501288374793930739013820542572132698079 : Int) * (1567575188131570639272779644094022867375958965981279501524380094574684650637 : Int) = (364885434513508559707021543438425652832234319273422605606856121263759351 : Int) * 1312698680560043104488169 * 1194162233379246115207902286643980222955842453984773 := rfl
  have hBridge23 : ((q11EdgeS002G035082F03LogY ^ 2) * q11EdgeS002G035082F03LogH3) = N3.frac (364885434513508559707021543438425652832234319273422605606856121263759351) (1567575188131570639272779644094022867375958965981279501524380094574684650637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1567575188131570639272779644094022867375958965981279501524380094574684650637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7837875940657853196363898220470114336879794829906397507621900472873423253185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1567575188131570639272779644094022867375958965981279501524380094574684650637 + (364885434513508559707021543438425652832234319273422605606856121263759351 : Int) * 5) * (7837875940657853196363898220470114336879794829906397507621900472873423253185 : Int) = (1569399615304138182071314751811214995640120137577646614552414375181003447392 : Int) * 5 * 1567575188131570639272779644094022867375958965981279501524380094574684650637 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082F03LogY ^ 2) * q11EdgeS002G035082F03LogH3)) = N3.frac (1569399615304138182071314751811214995640120137577646614552414375181003447392) (7837875940657853196363898220470114336879794829906397507621900472873423253185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7837875940657853196363898220470114336879794829906397507621900472873423253185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7837875940657853196363898220470114336879794829906397507621900472873423253185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1569399615304138182071314751811214995640120137577646614552414375181003447392 : Int) * 7837875940657853196363898220470114336879794829906397507621900472873423253185 = (1569399615304138182071314751811214995640120137577646614552414375181003447392 : Int) * 7837875940657853196363898220470114336879794829906397507621900472873423253185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082F03LogY ^ 2) * q11EdgeS002G035082F03LogH3)) = q11EdgeS002G035082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F03LogY ^ 2) 2 3 q11EdgeS002G035082F03LogH3 q11EdgeS002G035082F03LogH2 q11EdgeS002G035082F03LogH3_exact hBridge32
theorem q11EdgeS002G035082F03LogH1_exact : hsum (q11EdgeS002G035082F03LogY ^ 2) 1 5 = q11EdgeS002G035082F03LogH1 := by
  have hBridge1 : q11EdgeS002G035082F03LogY = N3.frac (46219003987) (1145730631763) := rfl
  have hInt2 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46219003987 : Int) * (46219003987 : Int) * (1312698680560043104488169 : Int) = (2136196329550321896169 : Int) * 1145730631763 * 1145730631763 := rfl
  have hBridge6 : (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) = N3.frac (2136196329550321896169) (1312698680560043104488169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F03LogY ^ 2) = (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) := pow_two q11EdgeS002G035082F03LogY
  have hBridge8 : (q11EdgeS002G035082F03LogY ^ 2) = N3.frac (2136196329550321896169) (1312698680560043104488169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F03LogH1 = N3.frac (3432942347596100586141797868601156101875285410019429324617429551128180068303918620067608705385864003) (10288769405694870596899821959808430679419108994738689748954762141779327475642630585561651442324068265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F03LogH2 = N3.frac (1569399615304138182071314751811214995640120137577646614552414375181003447392) (7837875940657853196363898220470114336879794829906397507621900472873423253185) := rfl
  have hInt19 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7837875940657853196363898220470114336879794829906397507621900472873423253185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10288769405694870596899821959808430679419108994738689748954762141779327475642630585561651442324068265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2136196329550321896169 : Int) * (1569399615304138182071314751811214995640120137577646614552414375181003447392 : Int) * (10288769405694870596899821959808430679419108994738689748954762141779327475642630585561651442324068265 : Int) = (3352545697810387175190548665012542068915745106532741632508837201737576423041758213724891277841248 : Int) * 1312698680560043104488169 * 7837875940657853196363898220470114336879794829906397507621900472873423253185 := rfl
  have hBridge23 : ((q11EdgeS002G035082F03LogY ^ 2) * q11EdgeS002G035082F03LogH2) = N3.frac (3352545697810387175190548665012542068915745106532741632508837201737576423041758213724891277841248) (10288769405694870596899821959808430679419108994738689748954762141779327475642630585561651442324068265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10288769405694870596899821959808430679419108994738689748954762141779327475642630585561651442324068265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10288769405694870596899821959808430679419108994738689748954762141779327475642630585561651442324068265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10288769405694870596899821959808430679419108994738689748954762141779327475642630585561651442324068265 + (3352545697810387175190548665012542068915745106532741632508837201737576423041758213724891277841248 : Int) * 3) * (10288769405694870596899821959808430679419108994738689748954762141779327475642630585561651442324068265 : Int) = (3432942347596100586141797868601156101875285410019429324617429551128180068303918620067608705385864003 : Int) * 3 * 10288769405694870596899821959808430679419108994738689748954762141779327475642630585561651442324068265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082F03LogY ^ 2) * q11EdgeS002G035082F03LogH2)) = N3.frac (3432942347596100586141797868601156101875285410019429324617429551128180068303918620067608705385864003) (10288769405694870596899821959808430679419108994738689748954762141779327475642630585561651442324068265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10288769405694870596899821959808430679419108994738689748954762141779327475642630585561651442324068265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10288769405694870596899821959808430679419108994738689748954762141779327475642630585561651442324068265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3432942347596100586141797868601156101875285410019429324617429551128180068303918620067608705385864003 : Int) * 10288769405694870596899821959808430679419108994738689748954762141779327475642630585561651442324068265 = (3432942347596100586141797868601156101875285410019429324617429551128180068303918620067608705385864003 : Int) * 10288769405694870596899821959808430679419108994738689748954762141779327475642630585561651442324068265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082F03LogY ^ 2) * q11EdgeS002G035082F03LogH2)) = q11EdgeS002G035082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F03LogY ^ 2) 1 4 q11EdgeS002G035082F03LogH2 q11EdgeS002G035082F03LogH1 q11EdgeS002G035082F03LogH2_exact hBridge32
theorem q11EdgeS002G035082F03LogH0_exact : hsum (q11EdgeS002G035082F03LogY ^ 2) 0 6 = q11EdgeS002G035082F03LogH0 := by
  have hBridge1 : q11EdgeS002G035082F03LogY = N3.frac (46219003987) (1145730631763) := rfl
  have hInt2 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46219003987 : Int) * (46219003987 : Int) * (1312698680560043104488169 : Int) = (2136196329550321896169 : Int) * 1145730631763 * 1145730631763 := rfl
  have hBridge6 : (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) = N3.frac (2136196329550321896169) (1312698680560043104488169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F03LogY ^ 2) = (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) := pow_two q11EdgeS002G035082F03LogY
  have hBridge8 : (q11EdgeS002G035082F03LogY ^ 2) = N3.frac (2136196329550321896169) (1312698680560043104488169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F03LogH0 = N3.frac (13513387462284688130038456058104190178138370739180313829397092793291484093016538678676924905158195128673111512934331961561292) (13506054023442195474649457256850308357581433493538033493051570137977893210085093243876062649279172731143684187986392640856785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F03LogH1 = N3.frac (3432942347596100586141797868601156101875285410019429324617429551128180068303918620067608705385864003) (10288769405694870596899821959808430679419108994738689748954762141779327475642630585561651442324068265) := rfl
  have hInt19 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10288769405694870596899821959808430679419108994738689748954762141779327475642630585561651442324068265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13506054023442195474649457256850308357581433493538033493051570137977893210085093243876062649279172731143684187986392640856785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2136196329550321896169 : Int) * (3432942347596100586141797868601156101875285410019429324617429551128180068303918620067608705385864003 : Int) * (13506054023442195474649457256850308357581433493538033493051570137977893210085093243876062649279172731143684187986392640856785 : Int) = (7333438842492655388998801253881820556937245642280336345522655313590882931445434800862255879022397529427324947939320704507 : Int) * 1312698680560043104488169 * 10288769405694870596899821959808430679419108994738689748954762141779327475642630585561651442324068265 := rfl
  have hBridge23 : ((q11EdgeS002G035082F03LogY ^ 2) * q11EdgeS002G035082F03LogH1) = N3.frac (7333438842492655388998801253881820556937245642280336345522655313590882931445434800862255879022397529427324947939320704507) (13506054023442195474649457256850308357581433493538033493051570137977893210085093243876062649279172731143684187986392640856785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13506054023442195474649457256850308357581433493538033493051570137977893210085093243876062649279172731143684187986392640856785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13506054023442195474649457256850308357581433493538033493051570137977893210085093243876062649279172731143684187986392640856785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13506054023442195474649457256850308357581433493538033493051570137977893210085093243876062649279172731143684187986392640856785 + (7333438842492655388998801253881820556937245642280336345522655313590882931445434800862255879022397529427324947939320704507 : Int) * 1) * (13506054023442195474649457256850308357581433493538033493051570137977893210085093243876062649279172731143684187986392640856785 : Int) = (13513387462284688130038456058104190178138370739180313829397092793291484093016538678676924905158195128673111512934331961561292 : Int) * 1 * 13506054023442195474649457256850308357581433493538033493051570137977893210085093243876062649279172731143684187986392640856785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082F03LogY ^ 2) * q11EdgeS002G035082F03LogH1)) = N3.frac (13513387462284688130038456058104190178138370739180313829397092793291484093016538678676924905158195128673111512934331961561292) (13506054023442195474649457256850308357581433493538033493051570137977893210085093243876062649279172731143684187986392640856785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13506054023442195474649457256850308357581433493538033493051570137977893210085093243876062649279172731143684187986392640856785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13506054023442195474649457256850308357581433493538033493051570137977893210085093243876062649279172731143684187986392640856785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13513387462284688130038456058104190178138370739180313829397092793291484093016538678676924905158195128673111512934331961561292 : Int) * 13506054023442195474649457256850308357581433493538033493051570137977893210085093243876062649279172731143684187986392640856785 = (13513387462284688130038456058104190178138370739180313829397092793291484093016538678676924905158195128673111512934331961561292 : Int) * 13506054023442195474649457256850308357581433493538033493051570137977893210085093243876062649279172731143684187986392640856785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082F03LogY ^ 2) * q11EdgeS002G035082F03LogH1)) = q11EdgeS002G035082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F03LogY ^ 2) 0 5 q11EdgeS002G035082F03LogH1 q11EdgeS002G035082F03LogH0 q11EdgeS002G035082F03LogH1_exact hBridge32
theorem q11EdgeS002G035082F03LogP0_exact : (q11EdgeS002G035082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G035082F03LogP0 := by
  have hBridge1 : q11EdgeS002G035082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G035082F03LogP1_exact : (q11EdgeS002G035082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G035082F03LogP1 := by
  have hBridge1 : q11EdgeS002G035082F03LogP1 = N3.frac (2136196329550321896169) (1312698680560043104488169) := rfl
  have hBridge2 : q11EdgeS002G035082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082F03LogY = N3.frac (46219003987) (1145730631763) := rfl
  have hInt4 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46219003987 : Int) * (46219003987 : Int) * (1312698680560043104488169 : Int) = (2136196329550321896169 : Int) * 1145730631763 * 1145730631763 := rfl
  have hBridge8 : (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) = N3.frac (2136196329550321896169) (1312698680560043104488169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F03LogY ^ 2) = (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) := pow_two q11EdgeS002G035082F03LogY
  have hBridge10 : (q11EdgeS002G035082F03LogY ^ 2) = N3.frac (2136196329550321896169) (1312698680560043104488169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2136196329550321896169 : Int) * (1312698680560043104488169 : Int) = (2136196329550321896169 : Int) * 1 * 1312698680560043104488169 := rfl
  have hBridge15 : (q11EdgeS002G035082F03LogP0 * (q11EdgeS002G035082F03LogY ^ 2)) = N3.frac (2136196329550321896169) (1312698680560043104488169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2136196329550321896169 : Int) * 1312698680560043104488169 = (2136196329550321896169 : Int) * 1312698680560043104488169 := rfl
  have hBridge19 : (q11EdgeS002G035082F03LogP0 * (q11EdgeS002G035082F03LogY ^ 2)) = q11EdgeS002G035082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F03LogY ^ 2) 0 q11EdgeS002G035082F03LogP0 q11EdgeS002G035082F03LogP1 q11EdgeS002G035082F03LogP0_exact hBridge19
theorem q11EdgeS002G035082F03LogP2_exact : (q11EdgeS002G035082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G035082F03LogP2 := by
  have hBridge1 : q11EdgeS002G035082F03LogP2 = N3.frac (4563334758384267470031928116605043616876561) (1723177825944078088323091322718586180311460972561) := rfl
  have hBridge2 : q11EdgeS002G035082F03LogP1 = N3.frac (2136196329550321896169) (1312698680560043104488169) := rfl
  have hBridge3 : q11EdgeS002G035082F03LogY = N3.frac (46219003987) (1145730631763) := rfl
  have hInt4 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46219003987 : Int) * (46219003987 : Int) * (1312698680560043104488169 : Int) = (2136196329550321896169 : Int) * 1145730631763 * 1145730631763 := rfl
  have hBridge8 : (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) = N3.frac (2136196329550321896169) (1312698680560043104488169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F03LogY ^ 2) = (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) := pow_two q11EdgeS002G035082F03LogY
  have hBridge10 : (q11EdgeS002G035082F03LogY ^ 2) = N3.frac (2136196329550321896169) (1312698680560043104488169) := hBridge9.trans hBridge8
  have hInt11 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1723177825944078088323091322718586180311460972561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2136196329550321896169 : Int) * (2136196329550321896169 : Int) * (1723177825944078088323091322718586180311460972561 : Int) = (4563334758384267470031928116605043616876561 : Int) * 1312698680560043104488169 * 1312698680560043104488169 := rfl
  have hBridge15 : (q11EdgeS002G035082F03LogP1 * (q11EdgeS002G035082F03LogY ^ 2)) = N3.frac (4563334758384267470031928116605043616876561) (1723177825944078088323091322718586180311460972561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1723177825944078088323091322718586180311460972561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1723177825944078088323091322718586180311460972561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4563334758384267470031928116605043616876561 : Int) * 1723177825944078088323091322718586180311460972561 = (4563334758384267470031928116605043616876561 : Int) * 1723177825944078088323091322718586180311460972561 := rfl
  have hBridge19 : (q11EdgeS002G035082F03LogP1 * (q11EdgeS002G035082F03LogY ^ 2)) = q11EdgeS002G035082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F03LogY ^ 2) 1 q11EdgeS002G035082F03LogP1 q11EdgeS002G035082F03LogP2 q11EdgeS002G035082F03LogP1_exact hBridge19
theorem q11EdgeS002G035082F03LogP3_exact : (q11EdgeS002G035082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G035082F03LogP3 := by
  have hBridge1 : q11EdgeS002G035082F03LogP3 = N3.frac (9748178961369877177924257900329613181357784592453028018731794809) (2262013258487114919585540611968286965910474698385684706384386860858130809) := rfl
  have hBridge2 : q11EdgeS002G035082F03LogP2 = N3.frac (4563334758384267470031928116605043616876561) (1723177825944078088323091322718586180311460972561) := rfl
  have hBridge3 : q11EdgeS002G035082F03LogY = N3.frac (46219003987) (1145730631763) := rfl
  have hInt4 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46219003987 : Int) * (46219003987 : Int) * (1312698680560043104488169 : Int) = (2136196329550321896169 : Int) * 1145730631763 * 1145730631763 := rfl
  have hBridge8 : (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) = N3.frac (2136196329550321896169) (1312698680560043104488169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F03LogY ^ 2) = (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) := pow_two q11EdgeS002G035082F03LogY
  have hBridge10 : (q11EdgeS002G035082F03LogY ^ 2) = N3.frac (2136196329550321896169) (1312698680560043104488169) := hBridge9.trans hBridge8
  have hInt11 : (1723177825944078088323091322718586180311460972561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2262013258487114919585540611968286965910474698385684706384386860858130809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4563334758384267470031928116605043616876561 : Int) * (2136196329550321896169 : Int) * (2262013258487114919585540611968286965910474698385684706384386860858130809 : Int) = (9748178961369877177924257900329613181357784592453028018731794809 : Int) * 1723177825944078088323091322718586180311460972561 * 1312698680560043104488169 := rfl
  have hBridge15 : (q11EdgeS002G035082F03LogP2 * (q11EdgeS002G035082F03LogY ^ 2)) = N3.frac (9748178961369877177924257900329613181357784592453028018731794809) (2262013258487114919585540611968286965910474698385684706384386860858130809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2262013258487114919585540611968286965910474698385684706384386860858130809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2262013258487114919585540611968286965910474698385684706384386860858130809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9748178961369877177924257900329613181357784592453028018731794809 : Int) * 2262013258487114919585540611968286965910474698385684706384386860858130809 = (9748178961369877177924257900329613181357784592453028018731794809 : Int) * 2262013258487114919585540611968286965910474698385684706384386860858130809 := rfl
  have hBridge19 : (q11EdgeS002G035082F03LogP2 * (q11EdgeS002G035082F03LogY ^ 2)) = q11EdgeS002G035082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F03LogY ^ 2) 2 q11EdgeS002G035082F03LogP2 q11EdgeS002G035082F03LogP3 q11EdgeS002G035082F03LogP2_exact hBridge19
theorem q11EdgeS002G035082F03LogP4_exact : (q11EdgeS002G035082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G035082F03LogP4 := by
  have hBridge1 : q11EdgeS002G035082F03LogP4 = N3.frac (20824024117078000768878503377047283763178082018038032057476806572901222730937511186721) (2969341819825359479624768242368955463035817891699477561025905380022893932364395551388643994898721) := rfl
  have hBridge2 : q11EdgeS002G035082F03LogP3 = N3.frac (9748178961369877177924257900329613181357784592453028018731794809) (2262013258487114919585540611968286965910474698385684706384386860858130809) := rfl
  have hBridge3 : q11EdgeS002G035082F03LogY = N3.frac (46219003987) (1145730631763) := rfl
  have hInt4 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46219003987 : Int) * (46219003987 : Int) * (1312698680560043104488169 : Int) = (2136196329550321896169 : Int) * 1145730631763 * 1145730631763 := rfl
  have hBridge8 : (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) = N3.frac (2136196329550321896169) (1312698680560043104488169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F03LogY ^ 2) = (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) := pow_two q11EdgeS002G035082F03LogY
  have hBridge10 : (q11EdgeS002G035082F03LogY ^ 2) = N3.frac (2136196329550321896169) (1312698680560043104488169) := hBridge9.trans hBridge8
  have hInt11 : (2262013258487114919585540611968286965910474698385684706384386860858130809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2969341819825359479624768242368955463035817891699477561025905380022893932364395551388643994898721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9748178961369877177924257900329613181357784592453028018731794809 : Int) * (2136196329550321896169 : Int) * (2969341819825359479624768242368955463035817891699477561025905380022893932364395551388643994898721 : Int) = (20824024117078000768878503377047283763178082018038032057476806572901222730937511186721 : Int) * 2262013258487114919585540611968286965910474698385684706384386860858130809 * 1312698680560043104488169 := rfl
  have hBridge15 : (q11EdgeS002G035082F03LogP3 * (q11EdgeS002G035082F03LogY ^ 2)) = N3.frac (20824024117078000768878503377047283763178082018038032057476806572901222730937511186721) (2969341819825359479624768242368955463035817891699477561025905380022893932364395551388643994898721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2969341819825359479624768242368955463035817891699477561025905380022893932364395551388643994898721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2969341819825359479624768242368955463035817891699477561025905380022893932364395551388643994898721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20824024117078000768878503377047283763178082018038032057476806572901222730937511186721 : Int) * 2969341819825359479624768242368955463035817891699477561025905380022893932364395551388643994898721 = (20824024117078000768878503377047283763178082018038032057476806572901222730937511186721 : Int) * 2969341819825359479624768242368955463035817891699477561025905380022893932364395551388643994898721 := rfl
  have hBridge19 : (q11EdgeS002G035082F03LogP3 * (q11EdgeS002G035082F03LogY ^ 2)) = q11EdgeS002G035082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F03LogY ^ 2) 3 q11EdgeS002G035082F03LogP3 q11EdgeS002G035082F03LogP4 q11EdgeS002G035082F03LogP3_exact hBridge19
theorem q11EdgeS002G035082F03LogP5_exact : (q11EdgeS002G035082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G035082F03LogP5 := by
  have hBridge1 : q11EdgeS002G035082F03LogP5 = N3.frac (44484203885369407887116787799867368336361855333116923901353563066702507464377909550297969402534950133571849) (3897851089016506630490463854790853782851784558019634485729168870989290969721527631710263390845360095568162824815697731849) := rfl
  have hBridge2 : q11EdgeS002G035082F03LogP4 = N3.frac (20824024117078000768878503377047283763178082018038032057476806572901222730937511186721) (2969341819825359479624768242368955463035817891699477561025905380022893932364395551388643994898721) := rfl
  have hBridge3 : q11EdgeS002G035082F03LogY = N3.frac (46219003987) (1145730631763) := rfl
  have hInt4 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46219003987 : Int) * (46219003987 : Int) * (1312698680560043104488169 : Int) = (2136196329550321896169 : Int) * 1145730631763 * 1145730631763 := rfl
  have hBridge8 : (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) = N3.frac (2136196329550321896169) (1312698680560043104488169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F03LogY ^ 2) = (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) := pow_two q11EdgeS002G035082F03LogY
  have hBridge10 : (q11EdgeS002G035082F03LogY ^ 2) = N3.frac (2136196329550321896169) (1312698680560043104488169) := hBridge9.trans hBridge8
  have hInt11 : (2969341819825359479624768242368955463035817891699477561025905380022893932364395551388643994898721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3897851089016506630490463854790853782851784558019634485729168870989290969721527631710263390845360095568162824815697731849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20824024117078000768878503377047283763178082018038032057476806572901222730937511186721 : Int) * (2136196329550321896169 : Int) * (3897851089016506630490463854790853782851784558019634485729168870989290969721527631710263390845360095568162824815697731849 : Int) = (44484203885369407887116787799867368336361855333116923901353563066702507464377909550297969402534950133571849 : Int) * 2969341819825359479624768242368955463035817891699477561025905380022893932364395551388643994898721 * 1312698680560043104488169 := rfl
  have hBridge15 : (q11EdgeS002G035082F03LogP4 * (q11EdgeS002G035082F03LogY ^ 2)) = N3.frac (44484203885369407887116787799867368336361855333116923901353563066702507464377909550297969402534950133571849) (3897851089016506630490463854790853782851784558019634485729168870989290969721527631710263390845360095568162824815697731849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3897851089016506630490463854790853782851784558019634485729168870989290969721527631710263390845360095568162824815697731849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3897851089016506630490463854790853782851784558019634485729168870989290969721527631710263390845360095568162824815697731849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44484203885369407887116787799867368336361855333116923901353563066702507464377909550297969402534950133571849 : Int) * 3897851089016506630490463854790853782851784558019634485729168870989290969721527631710263390845360095568162824815697731849 = (44484203885369407887116787799867368336361855333116923901353563066702507464377909550297969402534950133571849 : Int) * 3897851089016506630490463854790853782851784558019634485729168870989290969721527631710263390845360095568162824815697731849 := rfl
  have hBridge19 : (q11EdgeS002G035082F03LogP4 * (q11EdgeS002G035082F03LogY ^ 2)) = q11EdgeS002G035082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F03LogY ^ 2) 4 q11EdgeS002G035082F03LogP4 q11EdgeS002G035082F03LogP5 q11EdgeS002G035082F03LogP4_exact hBridge19
theorem q11EdgeS002G035082F03LogP6_exact : (q11EdgeS002G035082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G035082F03LogP6 := by
  have hBridge1 : q11EdgeS002G035082F03LogP6 = N3.frac (95026993062894297369127418157811553495402448407808052183687610256537248513051239184063890499565836370087621284343440766479346481) (5116703981571495376781474403622224881759318497844609299632715820681826935202309993753574429497801442087969411325956800357782323017927965354994481) := rfl
  have hBridge2 : q11EdgeS002G035082F03LogP5 = N3.frac (44484203885369407887116787799867368336361855333116923901353563066702507464377909550297969402534950133571849) (3897851089016506630490463854790853782851784558019634485729168870989290969721527631710263390845360095568162824815697731849) := rfl
  have hBridge3 : q11EdgeS002G035082F03LogY = N3.frac (46219003987) (1145730631763) := rfl
  have hInt4 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46219003987 : Int) * (46219003987 : Int) * (1312698680560043104488169 : Int) = (2136196329550321896169 : Int) * 1145730631763 * 1145730631763 := rfl
  have hBridge8 : (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) = N3.frac (2136196329550321896169) (1312698680560043104488169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F03LogY ^ 2) = (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) := pow_two q11EdgeS002G035082F03LogY
  have hBridge10 : (q11EdgeS002G035082F03LogY ^ 2) = N3.frac (2136196329550321896169) (1312698680560043104488169) := hBridge9.trans hBridge8
  have hInt11 : (3897851089016506630490463854790853782851784558019634485729168870989290969721527631710263390845360095568162824815697731849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5116703981571495376781474403622224881759318497844609299632715820681826935202309993753574429497801442087969411325956800357782323017927965354994481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44484203885369407887116787799867368336361855333116923901353563066702507464377909550297969402534950133571849 : Int) * (2136196329550321896169 : Int) * (5116703981571495376781474403622224881759318497844609299632715820681826935202309993753574429497801442087969411325956800357782323017927965354994481 : Int) = (95026993062894297369127418157811553495402448407808052183687610256537248513051239184063890499565836370087621284343440766479346481 : Int) * 3897851089016506630490463854790853782851784558019634485729168870989290969721527631710263390845360095568162824815697731849 * 1312698680560043104488169 := rfl
  have hBridge15 : (q11EdgeS002G035082F03LogP5 * (q11EdgeS002G035082F03LogY ^ 2)) = N3.frac (95026993062894297369127418157811553495402448407808052183687610256537248513051239184063890499565836370087621284343440766479346481) (5116703981571495376781474403622224881759318497844609299632715820681826935202309993753574429497801442087969411325956800357782323017927965354994481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5116703981571495376781474403622224881759318497844609299632715820681826935202309993753574429497801442087969411325956800357782323017927965354994481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5116703981571495376781474403622224881759318497844609299632715820681826935202309993753574429497801442087969411325956800357782323017927965354994481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95026993062894297369127418157811553495402448407808052183687610256537248513051239184063890499565836370087621284343440766479346481 : Int) * 5116703981571495376781474403622224881759318497844609299632715820681826935202309993753574429497801442087969411325956800357782323017927965354994481 = (95026993062894297369127418157811553495402448407808052183687610256537248513051239184063890499565836370087621284343440766479346481 : Int) * 5116703981571495376781474403622224881759318497844609299632715820681826935202309993753574429497801442087969411325956800357782323017927965354994481 := rfl
  have hBridge19 : (q11EdgeS002G035082F03LogP5 * (q11EdgeS002G035082F03LogY ^ 2)) = q11EdgeS002G035082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F03LogY ^ 2) 5 q11EdgeS002G035082F03LogP5 q11EdgeS002G035082F03LogP6 q11EdgeS002G035082F03LogP5_exact hBridge19
def q11EdgeS002G035082F03LogPositive : QI := ⟨((243710883175 : Rat) / 68719476736), ((1949687065401 : Rat) / 549755813888)⟩
theorem q11EdgeS002G035082F03LogPositive_exact : logPos q11EdgeS002G035082F03LogArgument q11EdgeS002G035082F03LogK = q11EdgeS002G035082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G035082F03LogArgument q11EdgeS002G035082F03LogK q11EdgeS002G035082F03LogDown q11EdgeS002G035082F03LogUp q11EdgeS002G035082F03LogY q11EdgeS002G035082F03LogH0 q11EdgeS002G035082F03LogP6 q11EdgeS002G035082F03LogPositive
    q11EdgeS002G035082F03LogDown_exact q11EdgeS002G035082F03LogUp_exact q11EdgeS002G035082F03LogY_exact q11EdgeS002G035082F03LogH0_exact q11EdgeS002G035082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F03LogDown = N3.frac (595974817875) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G035082F03LogUp = N3.frac (1191949635751) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G035082F03LogY = N3.frac (46219003987) (1145730631763) := rfl
  have hBridge7 : q11EdgeS002G035082F03LogH0 = N3.frac (13513387462284688130038456058104190178138370739180313829397092793291484093016538678676924905158195128673111512934331961561292) (13506054023442195474649457256850308357581433493538033493051570137977893210085093243876062649279172731143684187986392640856785) := rfl
  have hBridge8 : q11EdgeS002G035082F03LogP6 = N3.frac (95026993062894297369127418157811553495402448407808052183687610256537248513051239184063890499565836370087621284343440766479346481) (5116703981571495376781474403622224881759318497844609299632715820681826935202309993753574429497801442087969411325956800357782323017927965354994481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (595974817875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595974817874 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G035082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1145730631763 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1145730631762 rfl
  have hInt15 : (0 : Int) * 1145730631763 ≤ (46219003987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46219003987 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G035082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13506054023442195474649457256850308357581433493538033493051570137977893210085093243876062649279172731143684187986392640856785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15474299808903634633081862313856168754053134707270499292062629124924516666918541965294884290031594069811255430229003295256218243655061955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46219003987 : Int) * (13513387462284688130038456058104190178138370739180313829397092793291484093016538678676924905158195128673111512934331961561292 : Int) * (15474299808903634633081862313856168754053134707270499292062629124924516666918541965294884290031594069811255430229003295256218243655061955 : Int) = (624575308997211812811298975012841869504783597431859061992815469619348070148278480046708504076406217517866519036007491000582885692871204 : Int) * 1145730631763 * 13506054023442195474649457256850308357581433493538033493051570137977893210085093243876062649279172731143684187986392640856785 := rfl
  have hBridge21 : (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogH0) = N3.frac (624575308997211812811298975012841869504783597431859061992815469619348070148278480046708504076406217517866519036007491000582885692871204) (15474299808903634633081862313856168754053134707270499292062629124924516666918541965294884290031594069811255430229003295256218243655061955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (15474299808903634633081862313856168754053134707270499292062629124924516666918541965294884290031594069811255430229003295256218243655061955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15474299808903634633081862313856168754053134707270499292062629124924516666918541965294884290031594069811255430229003295256218243655061955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (624575308997211812811298975012841869504783597431859061992815469619348070148278480046708504076406217517866519036007491000582885692871204 : Int) * (15474299808903634633081862313856168754053134707270499292062629124924516666918541965294884290031594069811255430229003295256218243655061955 : Int) = (1249150617994423625622597950025683739009567194863718123985630939238696140296556960093417008152812435035733038072014982001165771385742408 : Int) * 1 * 15474299808903634633081862313856168754053134707270499292062629124924516666918541965294884290031594069811255430229003295256218243655061955 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogH0)) = N3.frac (1249150617994423625622597950025683739009567194863718123985630939238696140296556960093417008152812435035733038072014982001165771385742408) (15474299808903634633081862313856168754053134707270499292062629124924516666918541965294884290031594069811255430229003295256218243655061955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5116703981571495376781474403622224881759318497844609299632715820681826935202309993753574429497801442087969411325956800357782323017927965354994481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5862364485350166907592472390056705369365761957447836366672096461093234595882372693360251414847958349062981651460307692394368005384964344521403003283508300003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46219003987 : Int) * (95026993062894297369127418157811553495402448407808052183687610256537248513051239184063890499565836370087621284343440766479346481 : Int) * (5862364485350166907592472390056705369365761957447836366672096461093234595882372693360251414847958349062981651460307692394368005384964344521403003283508300003 : Int) = (4392052971246532871863263750546908386198669549130042165808561714809397181838725045383539581862164812958069375680415549463207250958493419747 : Int) * 1145730631763 * 5116703981571495376781474403622224881759318497844609299632715820681826935202309993753574429497801442087969411325956800357782323017927965354994481 := rfl
  have hBridge31 : (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogP6) = N3.frac (4392052971246532871863263750546908386198669549130042165808561714809397181838725045383539581862164812958069375680415549463207250958493419747) (5862364485350166907592472390056705369365761957447836366672096461093234595882372693360251414847958349062981651460307692394368005384964344521403003283508300003) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1145730631763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (46219003987 : Int) * (46219003987 : Int) * (1312698680560043104488169 : Int) = (2136196329550321896169 : Int) * 1145730631763 * 1145730631763 := rfl
  have hBridge36 : (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) = N3.frac (2136196329550321896169) (1312698680560043104488169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G035082F03LogY ^ 2) = (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogY) := pow_two q11EdgeS002G035082F03LogY
  have hBridge38 : (q11EdgeS002G035082F03LogY ^ 2) = N3.frac (2136196329550321896169) (1312698680560043104488169) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1312698680560043104488169 - (2136196329550321896169 : Int) * 1) * (1312698680560043104488169 : Int) = (1310562484230492782592000 : Int) * 1 * 1312698680560043104488169 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G035082F03LogY ^ 2)) = N3.frac (1310562484230492782592000) (1312698680560043104488169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5862364485350166907592472390056705369365761957447836366672096461093234595882372693360251414847958349062981651460307692394368005384964344521403003283508300003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1312698680560043104488169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5852824473097889507352740736725791492721843943357307679372245155726551908119861129066043670827337528555139051239138070946472692397413659881554545060347904000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1310562484230492782592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4392052971246532871863263750546908386198669549130042165808561714809397181838725045383539581862164812958069375680415549463207250958493419747 : Int) * 1312698680560043104488169 * (5852824473097889507352740736725791492721843943357307679372245155726551908119861129066043670827337528555139051239138070946472692397413659881554545060347904000 : Int) = (4392052971246532871863263750546908386198669549130042165808561714809397181838725045383539581862164812958069375680415549463207250958493419747 : Int) * 5862364485350166907592472390056705369365761957447836366672096461093234595882372693360251414847958349062981651460307692394368005384964344521403003283508300003 * (1310562484230492782592000 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogP6) / ((1 : Rat) - (q11EdgeS002G035082F03LogY ^ 2))) = N3.frac (4392052971246532871863263750546908386198669549130042165808561714809397181838725045383539581862164812958069375680415549463207250958493419747) (5852824473097889507352740736725791492721843943357307679372245155726551908119861129066043670827337528555139051239138070946472692397413659881554545060347904000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5852824473097889507352740736725791492721843943357307679372245155726551908119861129066043670827337528555139051239138070946472692397413659881554545060347904000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2926412236548944753676370368362895746360921971678653839686122577863275954059930564533021835413668764277569525619569035473236346198706829940777272530173952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (4392052971246532871863263750546908386198669549130042165808561714809397181838725045383539581862164812958069375680415549463207250958493419747 : Int) * (2926412236548944753676370368362895746360921971678653839686122577863275954059930564533021835413668764277569525619569035473236346198706829940777272530173952000 : Int) = (4392052971246532871863263750546908386198669549130042165808561714809397181838725045383539581862164812958069375680415549463207250958493419747 : Int) * 1 * 5852824473097889507352740736725791492721843943357307679372245155726551908119861129066043670827337528555139051239138070946472692397413659881554545060347904000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogP6) / ((1 : Rat) - (q11EdgeS002G035082F03LogY ^ 2)))) = N3.frac (4392052971246532871863263750546908386198669549130042165808561714809397181838725045383539581862164812958069375680415549463207250958493419747) (2926412236548944753676370368362895746360921971678653839686122577863275954059930564533021835413668764277569525619569035473236346198706829940777272530173952000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G035082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G035082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G035082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G035082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1191949635751 : Int) * 549755813888 - (595974817875 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G035082F03LogUp - q11EdgeS002G035082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1191949635750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (595974817875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1191949635750 : Int) = (1 : Int) * 1099511627776 * (595974817875 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G035082F03LogUp - q11EdgeS002G035082F03LogDown) / q11EdgeS002G035082F03LogDown) = N3.frac (1) (1191949635750) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (15474299808903634633081862313856168754053134707270499292062629124924516666918541965294884290031594069811255430229003295256218243655061955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2926412236548944753676370368362895746360921971678653839686122577863275954059930564533021835413668764277569525619569035473236346198706829940777272530173952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (676001226642806238099241555091828917409372975457769036967494315486416745387843960407128043980557484548118560418120447194317595971901277716319549954470182912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1249150617994423625622597950025683739009567194863718123985630939238696140296556960093417008152812435035733038072014982001165771385742408 : Int) * 2926412236548944753676370368362895746360921971678653839686122577863275954059930564533021835413668764277569525619569035473236346198706829940777272530173952000 - (4392052971246532871863263750546908386198669549130042165808561714809397181838725045383539581862164812958069375680415549463207250958493419747 : Int) * 15474299808903634633081862313856168754053134707270499292062629124924516666918541965294884290031594069811255430229003295256218243655061955) * (676001226642806238099241555091828917409372975457769036967494315486416745387843960407128043980557484548118560418120447194317595971901277716319549954470182912000 : Int) = (54569664569894236544178735099649100423995436474903773018112892306177220203494301803243960997306331280305030164458990359764231295451880995572037409109972089643 : Int) * 15474299808903634633081862313856168754053134707270499292062629124924516666918541965294884290031594069811255430229003295256218243655061955 * 2926412236548944753676370368362895746360921971678653839686122577863275954059930564533021835413668764277569525619569035473236346198706829940777272530173952000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogP6) / ((1 : Rat) - (q11EdgeS002G035082F03LogY ^ 2))))) = N3.frac (54569664569894236544178735099649100423995436474903773018112892306177220203494301803243960997306331280305030164458990359764231295451880995572037409109972089643) (676001226642806238099241555091828917409372975457769036967494315486416745387843960407128043980557484548118560418120447194317595971901277716319549954470182912000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G035082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (676001226642806238099241555091828917409372975457769036967494315486416745387843960407128043980557484548118560418120447194317595971901277716319549954470182912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (515748006166691771010773891519034513404367809644904355596538021458753010092044037175848422226377475393767212233063085322813107278367063687377586330009600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((54569664569894236544178735099649100423995436474903773018112892306177220203494301803243960997306331280305030164458990359764231295451880995572037409109972089643 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 676001226642806238099241555091828917409372975457769036967494315486416745387843960407128043980557484548118560418120447194317595971901277716319549954470182912000) * (515748006166691771010773891519034513404367809644904355596538021458753010092044037175848422226377475393767212233063085322813107278367063687377586330009600000000000000000000 : Int) = (1829079731813448236665768715668881461137684882388923875685178548919529934949078167547941749054659543523842641867916300520164728657492377804687489701363859738035518619386391 : Int) * 676001226642806238099241555091828917409372975457769036967494315486416745387843960407128043980557484548118560418120447194317595971901277716319549954470182912000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogP6) / ((1 : Rat) - (q11EdgeS002G035082F03LogY ^ 2))))) + ((q11EdgeS002G035082F03LogK : Rat) * L2.lo)) = N3.frac (1829079731813448236665768715668881461137684882388923875685178548919529934949078167547941749054659543523842641867916300520164728657492377804687489701363859738035518619386391) (515748006166691771010773891519034513404367809644904355596538021458753010092044037175848422226377475393767212233063085322813107278367063687377586330009600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (15474299808903634633081862313856168754053134707270499292062629124924516666918541965294884290031594069811255430229003295256218243655061955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2926412236548944753676370368362895746360921971678653839686122577863275954059930564533021835413668764277569525619569035473236346198706829940777272530173952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (676001226642806238099241555091828917409372975457769036967494315486416745387843960407128043980557484548118560418120447194317595971901277716319549954470182912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1249150617994423625622597950025683739009567194863718123985630939238696140296556960093417008152812435035733038072014982001165771385742408 : Int) * 2926412236548944753676370368362895746360921971678653839686122577863275954059930564533021835413668764277569525619569035473236346198706829940777272530173952000 + (4392052971246532871863263750546908386198669549130042165808561714809397181838725045383539581862164812958069375680415549463207250958493419747 : Int) * 15474299808903634633081862313856168754053134707270499292062629124924516666918541965294884290031594069811255430229003295256218243655061955) * (676001226642806238099241555091828917409372975457769036967494315486416745387843960407128043980557484548118560418120447194317595971901277716319549954470182912000 : Int) = (54569664569894238573307207815547287224823289227575447441898224004256700807049814045185459006797302247500316984779133946392282859803864847573787351933932012757 : Int) * 15474299808903634633081862313856168754053134707270499292062629124924516666918541965294884290031594069811255430229003295256218243655061955 * 2926412236548944753676370368362895746360921971678653839686122577863275954059930564533021835413668764277569525619569035473236346198706829940777272530173952000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogP6) / ((1 : Rat) - (q11EdgeS002G035082F03LogY ^ 2))))) = N3.frac (54569664569894238573307207815547287224823289227575447441898224004256700807049814045185459006797302247500316984779133946392282859803864847573787351933932012757) (676001226642806238099241555091828917409372975457769036967494315486416745387843960407128043980557484548118560418120447194317595971901277716319549954470182912000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (676001226642806238099241555091828917409372975457769036967494315486416745387843960407128043980557484548118560418120447194317595971901277716319549954470182912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1191949635750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (676001226642806238099241555091828917409372975457769036967494315486416745387843960407128043980557484548118560418120447194317595971901277716319549954470182912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((54569664569894238573307207815547287224823289227575447441898224004256700807049814045185459006797302247500316984779133946392282859803864847573787351933932012757 : Int) * 1191949635750 + (1 : Int) * 676001226642806238099241555091828917409372975457769036967494315486416745387843960407128043980557484548118560418120447194317595971901277716319549954470182912000) * (676001226642806238099241555091828917409372975457769036967494315486416745387843960407128043980557484548118560418120447194317595971901277716319549954470182912000 : Int) = (54569664570461377659026590517325374122562272757785711173217770268875368706572612104304580609672567058352923920984675347698189880124305929576023517067404641493 : Int) * 676001226642806238099241555091828917409372975457769036967494315486416745387843960407128043980557484548118560418120447194317595971901277716319549954470182912000 * 1191949635750 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogP6) / ((1 : Rat) - (q11EdgeS002G035082F03LogY ^ 2))))) + ((q11EdgeS002G035082F03LogUp - q11EdgeS002G035082F03LogDown) / q11EdgeS002G035082F03LogDown)) = N3.frac (54569664570461377659026590517325374122562272757785711173217770268875368706572612104304580609672567058352923920984675347698189880124305929576023517067404641493) (676001226642806238099241555091828917409372975457769036967494315486416745387843960407128043980557484548118560418120447194317595971901277716319549954470182912000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G035082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (676001226642806238099241555091828917409372975457769036967494315486416745387843960407128043980557484548118560418120447194317595971901277716319549954470182912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (515748006166691771010773891519034513404367809644904355596538021458753010092044037175848422226377475393767212233063085322813107278367063687377586330009600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((54569664570461377659026590517325374122562272757785711173217770268875368706572612104304580609672567058352923920984675347698189880124305929576023517067404641493 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 676001226642806238099241555091828917409372975457769036967494315486416745387843960407128043980557484548118560418120447194317595971901277716319549954470182912000) * (515748006166691771010773891519034513404367809644904355596538021458753010092044037175848422226377475393767212233063085322813107278367063687377586330009600000000000000000000 : Int) = (1829079731813880931000354181329655924706611155016442401947196174987635246295449461095375757339652109121440552921709995901843921304864072117718170615530835858359918758067689 : Int) * 676001226642806238099241555091828917409372975457769036967494315486416745387843960407128043980557484548118560418120447194317595971901277716319549954470182912000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogP6) / ((1 : Rat) - (q11EdgeS002G035082F03LogY ^ 2))))) + ((q11EdgeS002G035082F03LogUp - q11EdgeS002G035082F03LogDown) / q11EdgeS002G035082F03LogDown)) + ((q11EdgeS002G035082F03LogK : Rat) * L2.hi)) = N3.frac (1829079731813880931000354181329655924706611155016442401947196174987635246295449461095375757339652109121440552921709995901843921304864072117718170615530835858359918758067689) (515748006166691771010773891519034513404367809644904355596538021458753010092044037175848422226377475393767212233063085322813107278367063687377586330009600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (515748006166691771010773891519034513404367809644904355596538021458753010092044037175848422226377475393767212233063085322813107278367063687377586330009600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3899374130800 : Int) * 515748006166691771010773891519034513404367809644904355596538021458753010092044037175848422226377475393767212233063085322813107278367063687377586330009600000000000000000000 ≤ (1829079731813448236665768715668881461137684882388923875685178548919529934949078167547941749054659543523842641867916300520164728657492377804687489701363859738035518619386391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217238567247166746060074603327513233994027814176770724833238033072482213403862849985154951123931287833365422039718713431076889028496577546667592169902017705886958711996416 rfl
  have hInt114 : (1829079731813448236665768715668881461137684882388923875685178548919529934949078167547941749054659543523842641867916300520164728657492377804687489701363859738035518619386391 : Int) * 1099511627776 < ((3899374130800 : Int)+1) * 515748006166691771010773891519034513404367809644904355596538021458753010092044037175848422226377475393767212233063085322813107278367063687377586330009600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298509438919525024950699288191521279410339995468133630763299988386270796688181187190693471102446187560401790193344371891736218249870486140709994160107582294113041288003583 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogP6) / ((1 : Rat) - (q11EdgeS002G035082F03LogY ^ 2))))) + ((q11EdgeS002G035082F03LogK : Rat) * L2.lo))) = N3.frac (3899374130800) 1099511627776 := root129_rdn_cert (3899374130800 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (515748006166691771010773891519034513404367809644904355596538021458753010092044037175848422226377475393767212233063085322813107278367063687377586330009600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3899374130802 : Int)-1) * 515748006166691771010773891519034513404367809644904355596538021458753010092044037175848422226377475393767212233063085322813107278367063687377586330009600000000000000000000 < (1829079731813880931000354181329655924706611155016442401947196174987635246295449461095375757339652109121440552921709995901843921304864072117718170615530835858359918758067689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177243013229993497918382583291815109804907346479471089382461526253712322529710730181752441170891190733567719003038344049406163977575573624677658961494851358121064780529663 rfl
  have hInt118 : (1829079731813880931000354181329655924706611155016442401947196174987635246295449461095375757339652109121440552921709995901843921304864072117718170615530835858359918758067689 : Int) * 1099511627776 ≤ (3899374130802 : Int) * 515748006166691771010773891519034513404367809644904355596538021458753010092044037175848422226377475393767212233063085322813107278367063687377586330009600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 338504992936698273092391308227219403599460463165433266214076495205040687562333306994095981055486284660199493230024741273406943300791490062699927368514748641878935219470336 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogP6) / ((1 : Rat) - (q11EdgeS002G035082F03LogY ^ 2))))) + ((q11EdgeS002G035082F03LogUp - q11EdgeS002G035082F03LogDown) / q11EdgeS002G035082F03LogDown)) + ((q11EdgeS002G035082F03LogK : Rat) * L2.hi))) = N3.frac (3899374130802) 1099511627776 := root129_rup_cert (3899374130802 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G035082F03LogPositive.lo = N3.frac (243710883175) (68719476736) := rfl
  have hBridge121 : q11EdgeS002G035082F03LogPositive.hi = N3.frac (1949687065401) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3899374130800 : Int) * 68719476736 = (243710883175 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogP6) / ((1 : Rat) - (q11EdgeS002G035082F03LogY ^ 2))))) + ((q11EdgeS002G035082F03LogK : Rat) * L2.lo))) = q11EdgeS002G035082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3899374130802 : Int) * 549755813888 = (1949687065401 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082F03LogY * q11EdgeS002G035082F03LogP6) / ((1 : Rat) - (q11EdgeS002G035082F03LogY ^ 2))))) + ((q11EdgeS002G035082F03LogUp - q11EdgeS002G035082F03LogDown) / q11EdgeS002G035082F03LogDown)) + ((q11EdgeS002G035082F03LogK : Rat) * L2.hi))) = q11EdgeS002G035082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G035082F03LogValue : QI := ⟨((243710883175 : Rat) / 68719476736), ((1949687065401 : Rat) / 549755813888)⟩
theorem q11EdgeS002G035082F03LogValue_exact : logI q11EdgeS002G035082F03LogArgument = q11EdgeS002G035082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G035082F03LogArgument q11EdgeS002G035082F03LogK q11EdgeS002G035082F03LogPositive q11EdgeS002G035082F03LogValue q11EdgeS002G035082F03LogK_exact q11EdgeS002G035082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F03LogArgument = N3.frac (880995008896625331771682906067431563682130601) (25396004244882213731232465343880040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25396004244882213731232465343880040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25396004244882213731232465343880040024999999 rfl
  have hInt7 : (0 : Int) * 25396004244882213731232465343880040025000000 < (880995008896625331771682906067431563682130601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 880995008896625331771682906067431563682130600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G035082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082F03LogPositive.lo = N3.frac (243710883175) (68719476736) := rfl
  have hBridge10 : q11EdgeS002G035082F03LogPositive.hi = N3.frac (1949687065401) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G035082F03LogValue.lo = N3.frac (243710883175) (68719476736) := rfl
  have hBridge12 : q11EdgeS002G035082F03LogValue.hi = N3.frac (1949687065401) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (243710883175 : Int) * 68719476736 = (243710883175 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS002G035082F03LogPositive.lo = q11EdgeS002G035082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1949687065401 : Int) * 549755813888 = (1949687065401 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G035082F03LogPositive.hi = q11EdgeS002G035082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G035082F03AtanMagnitude : Rat := ((9888044102747045006767 : Rat) / 338995787550000000000)
def q11EdgeS002G035082F03AtanReduced : Rat := ((338995787550000000000 : Rat) / 9888044102747045006767)
def q11EdgeS002G035082F03AtanRatio : Rat := ((338995787550000000000 : Rat) / 9888044102747045006767)
def q11EdgeS002G035082F03AtanDown : Rat := ((18847499379 : Rat) / 549755813888)
def q11EdgeS002G035082F03AtanUp : Rat := ((37694998759 : Rat) / 1099511627776)
def q11EdgeS002G035082F03AtanIndex : Nat := 0
theorem q11EdgeS002G035082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G035082F03AtanArgument = q11EdgeS002G035082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G035082F03AtanArgument = N3.frac (9888044102747045006767) (338995787550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (338995787550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338995787549999999999 rfl
  have hInt5 : (0 : Int) * 338995787550000000000 ≤ (9888044102747045006767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9888044102747045006767 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G035082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G035082F03AtanMagnitude = N3.frac (9888044102747045006767) (338995787550000000000) := rfl
  have hInt8 : (338995787550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (338995787550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9888044102747045006767 : Int) * 338995787550000000000 = (9888044102747045006767 : Int) * 338995787550000000000 := rfl
  have hBridge11 : q11EdgeS002G035082F03AtanArgument = q11EdgeS002G035082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G035082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G035082F03AtanMagnitude = q11EdgeS002G035082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G035082F03AtanMagnitude = N3.frac (9888044102747045006767) (338995787550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (338995787550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338995787549999999999 rfl
  have hInt5 : (1 : Int) * 338995787550000000000 < (9888044102747045006767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9549048315197045006766 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G035082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (338995787550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9888044102747045006767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9888044102747045006767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 338995787550000000000 * (9888044102747045006767 : Int) = (338995787550000000000 : Int) * 1 * (9888044102747045006767 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G035082F03AtanMagnitude) = N3.frac (338995787550000000000) (9888044102747045006767) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G035082F03AtanReduced = N3.frac (338995787550000000000) (9888044102747045006767) := rfl
  have hInt14 : (9888044102747045006767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9888044102747045006767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (338995787550000000000 : Int) * 9888044102747045006767 = (338995787550000000000 : Int) * 9888044102747045006767 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G035082F03AtanMagnitude) = q11EdgeS002G035082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G035082F03AtanIndex_exact : atIdx q11EdgeS002G035082F03AtanReduced = q11EdgeS002G035082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G035082F03AtanReduced = N3.frac (338995787550000000000) (9888044102747045006767) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9888044102747045006767 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9888044102747045006766 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (338995787550000000000 : Int) * 8 < (1 : Int) * 9888044102747045006767 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7176077802347045006766 rfl
  have hBridge13 : q11EdgeS002G035082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G035082F03AtanIndex]
theorem q11EdgeS002G035082F03AtanRatio_exact : (q11EdgeS002G035082F03AtanReduced - (q11EdgeS002G035082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G035082F03AtanReduced * ((q11EdgeS002G035082F03AtanIndex : Rat) / 4)) = q11EdgeS002G035082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G035082F03AtanReduced = N3.frac (338995787550000000000) (9888044102747045006767) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G035082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G035082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G035082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G035082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9888044102747045006767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9888044102747045006767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((338995787550000000000 : Int) * 1 - (0 : Int) * 9888044102747045006767) * (9888044102747045006767 : Int) = (338995787550000000000 : Int) * 9888044102747045006767 * 1 := rfl
  have hBridge16 : (q11EdgeS002G035082F03AtanReduced - ((q11EdgeS002G035082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (338995787550000000000) (9888044102747045006767) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9888044102747045006767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (338995787550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9888044102747045006767 * 1 := rfl
  have hBridge22 : (q11EdgeS002G035082F03AtanReduced * ((q11EdgeS002G035082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G035082F03AtanReduced * ((q11EdgeS002G035082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9888044102747045006767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9888044102747045006767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (338995787550000000000 : Int) * 1 * (9888044102747045006767 : Int) = (338995787550000000000 : Int) * 9888044102747045006767 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082F03AtanReduced - ((q11EdgeS002G035082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082F03AtanReduced * ((q11EdgeS002G035082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (338995787550000000000) (9888044102747045006767) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G035082F03AtanRatio = N3.frac (338995787550000000000) (9888044102747045006767) := rfl
  have hInt35 : (9888044102747045006767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9888044102747045006767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (338995787550000000000 : Int) * 9888044102747045006767 = (338995787550000000000 : Int) * 9888044102747045006767 := rfl
  have hBridge38 : ((q11EdgeS002G035082F03AtanReduced - ((q11EdgeS002G035082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082F03AtanReduced * ((q11EdgeS002G035082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G035082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G035082F03AtanDown_exact : rdn q11EdgeS002G035082F03AtanRatio = q11EdgeS002G035082F03AtanDown := by
  have hBridge1 : q11EdgeS002G035082F03AtanRatio = N3.frac (338995787550000000000) (9888044102747045006767) := rfl
  have hInt2 : 0 < (9888044102747045006767 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (37694998758 : Int) * 9888044102747045006767 ≤ (338995787550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6208489070547833404614 rfl
  have hInt4 : (338995787550000000000 : Int) * 1099511627776 < ((37694998758 : Int)+1) * 9888044102747045006767 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3679555032199211602152 rfl
  have hBridge5 : (rdn q11EdgeS002G035082F03AtanRatio) = N3.frac (37694998758) 1099511627776 := root129_rdn_cert (37694998758 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082F03AtanDown = N3.frac (18847499379) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37694998758 : Int) * 549755813888 = (18847499379 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G035082F03AtanRatio) = q11EdgeS002G035082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G035082F03AtanUp_exact : rup q11EdgeS002G035082F03AtanRatio = q11EdgeS002G035082F03AtanUp := by
  have hBridge1 : q11EdgeS002G035082F03AtanRatio = N3.frac (338995787550000000000) (9888044102747045006767) := rfl
  have hInt2 : 0 < (9888044102747045006767 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((37694998759 : Int)-1) * 9888044102747045006767 < (338995787550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6208489070547833404613 rfl
  have hInt4 : (338995787550000000000 : Int) * 1099511627776 ≤ (37694998759 : Int) * 9888044102747045006767 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3679555032199211602153 rfl
  have hBridge5 : (rup q11EdgeS002G035082F03AtanRatio) = N3.frac (37694998759) 1099511627776 := root129_rup_cert (37694998759 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082F03AtanUp = N3.frac (37694998759) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37694998759 : Int) * 1099511627776 = (37694998759 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G035082F03AtanRatio) = q11EdgeS002G035082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G035082F03AtanH0 : Rat := ((970485331272262560752360076027824499947885386474259567272449247303836589120516918603289775421850861545258674623746928773 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G035082F03AtanH1 : Rat := ((3210060787035808235364299303749063160169767037694253118963369165216421494650462396076844941396361 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G035082F03AtanH2 : Rat := ((2123954869350607658345058584727286644800386159087957033812479561817932213 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G035082F03AtanH3 : Rat := ((1003864724728693442157214452513110381226536482551 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G035082F03AtanH4 : Rat := ((3321348949844657581971215 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G035082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082F03AtanP1 : Rat := ((355228232841405385641 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G035082F03AtanP2 : Rat := ((126187097407627719781024256409679928980881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G035082F03AtanP3 : Rat := ((44825219619497881569188106690839467396125926161927669920929721 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G035082F03AtanP4 : Rat := ((15923183552162126397954211139719539732423890826324492909566486708851699875263536161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G035082F03AtanP5 : Rat := ((5656364354443884335045205041342526332478349273939414486967081071214447984275351906364604592051553664201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G035082F03AtanP6 : Rat := ((2009300313936217806527466337936302134478453908012124737442588648804453467507401049295865611319249310114859916812249021137841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G035082F03AtanH6_exact : hsum (-q11EdgeS002G035082F03AtanDown ^ 2) 6 0 = q11EdgeS002G035082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G035082F03AtanDown = N3.frac (18847499379) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18847499379 : Int) * (18847499379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (355228232841405385641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F03AtanDown ^ 2) = (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) := pow_two q11EdgeS002G035082F03AtanDown
  have hBridge8 : (q11EdgeS002G035082F03AtanDown ^ 2) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F03AtanDown ^ 2)) = N3.frac (-355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G035082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G035082F03AtanH5_exact : hsum (-q11EdgeS002G035082F03AtanDown ^ 2) 5 1 = q11EdgeS002G035082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G035082F03AtanDown = N3.frac (18847499379) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18847499379 : Int) * (18847499379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (355228232841405385641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F03AtanDown ^ 2) = (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) := pow_two q11EdgeS002G035082F03AtanDown
  have hBridge8 : (q11EdgeS002G035082F03AtanDown ^ 2) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F03AtanDown ^ 2)) = N3.frac (-355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-355228232841405385641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F03AtanDown ^ 2)) * q11EdgeS002G035082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082F03AtanDown ^ 2)) * q11EdgeS002G035082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082F03AtanDown ^ 2)) * q11EdgeS002G035082F03AtanH6)) = q11EdgeS002G035082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F03AtanDown ^ 2) 5 0 q11EdgeS002G035082F03AtanH6 q11EdgeS002G035082F03AtanH5 q11EdgeS002G035082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ea5aa509367cf8ff : q11EdgeS002G035082F03AtanH4 = N3.frac (3321348949844657581971215) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G035082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F03AtanH4_exact : hsum (-q11EdgeS002G035082F03AtanDown ^ 2) 4 2 = q11EdgeS002G035082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G035082F03AtanDown = N3.frac (18847499379) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18847499379 : Int) * (18847499379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (355228232841405385641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F03AtanDown ^ 2) = (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) := pow_two q11EdgeS002G035082F03AtanDown
  have hBridge8 : (q11EdgeS002G035082F03AtanDown ^ 2) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F03AtanDown ^ 2)) = N3.frac (-355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F03AtanH4 = N3.frac (3321348949844657581971215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ea5aa509367cf8ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-355228232841405385641 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-355228232841405385641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F03AtanDown ^ 2)) * q11EdgeS002G035082F03AtanH5) = N3.frac (-355228232841405385641) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-355228232841405385641 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321348949844657581971215 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082F03AtanDown ^ 2)) * q11EdgeS002G035082F03AtanH5)) = N3.frac (3321348949844657581971215) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321348949844657581971215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321348949844657581971215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082F03AtanDown ^ 2)) * q11EdgeS002G035082F03AtanH5)) = q11EdgeS002G035082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F03AtanDown ^ 2) 4 1 q11EdgeS002G035082F03AtanH5 q11EdgeS002G035082F03AtanH4 q11EdgeS002G035082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4c046eb9059109be : q11EdgeS002G035082F03AtanH3 = N3.frac (1003864724728693442157214452513110381226536482551) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G035082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F03AtanH3_exact : hsum (-q11EdgeS002G035082F03AtanDown ^ 2) 3 3 = q11EdgeS002G035082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G035082F03AtanDown = N3.frac (18847499379) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18847499379 : Int) * (18847499379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (355228232841405385641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F03AtanDown ^ 2) = (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) := pow_two q11EdgeS002G035082F03AtanDown
  have hBridge8 : (q11EdgeS002G035082F03AtanDown ^ 2) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F03AtanDown ^ 2)) = N3.frac (-355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F03AtanH3 = N3.frac (1003864724728693442157214452513110381226536482551) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4c046eb9059109be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F03AtanH4 = N3.frac (3321348949844657581971215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ea5aa509367cf8ff
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-355228232841405385641 : Int) * (3321348949844657581971215 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-131092990900330586831267139904884969559591535 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F03AtanDown ^ 2)) * q11EdgeS002G035082F03AtanH4) = N3.frac (-131092990900330586831267139904884969559591535) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-131092990900330586831267139904884969559591535 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003864724728693442157214452513110381226536482551 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082F03AtanDown ^ 2)) * q11EdgeS002G035082F03AtanH4)) = N3.frac (1003864724728693442157214452513110381226536482551) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003864724728693442157214452513110381226536482551 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003864724728693442157214452513110381226536482551 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082F03AtanDown ^ 2)) * q11EdgeS002G035082F03AtanH4)) = q11EdgeS002G035082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F03AtanDown ^ 2) 3 2 q11EdgeS002G035082F03AtanH4 q11EdgeS002G035082F03AtanH3 q11EdgeS002G035082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a37939def2aad780 : q11EdgeS002G035082F03AtanH2 = N3.frac (2123954869350607658345058584727286644800386159087957033812479561817932213) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G035082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F03AtanH2_exact : hsum (-q11EdgeS002G035082F03AtanDown ^ 2) 2 4 = q11EdgeS002G035082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G035082F03AtanDown = N3.frac (18847499379) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18847499379 : Int) * (18847499379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (355228232841405385641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F03AtanDown ^ 2) = (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) := pow_two q11EdgeS002G035082F03AtanDown
  have hBridge8 : (q11EdgeS002G035082F03AtanDown ^ 2) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F03AtanDown ^ 2)) = N3.frac (-355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F03AtanH2 = N3.frac (2123954869350607658345058584727286644800386159087957033812479561817932213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a37939def2aad780
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F03AtanH3 = N3.frac (1003864724728693442157214452513110381226536482551) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4c046eb9059109be
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-355228232841405385641 : Int) * (1003864724728693442157214452513110381226536482551 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-356601092177197636969244170807438910911080868104405035515579822450191 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F03AtanDown ^ 2)) * q11EdgeS002G035082F03AtanH3) = N3.frac (-356601092177197636969244170807438910911080868104405035515579822450191) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-356601092177197636969244170807438910911080868104405035515579822450191 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2123954869350607658345058584727286644800386159087957033812479561817932213 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082F03AtanDown ^ 2)) * q11EdgeS002G035082F03AtanH3)) = N3.frac (2123954869350607658345058584727286644800386159087957033812479561817932213) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2123954869350607658345058584727286644800386159087957033812479561817932213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2123954869350607658345058584727286644800386159087957033812479561817932213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082F03AtanDown ^ 2)) * q11EdgeS002G035082F03AtanH3)) = q11EdgeS002G035082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F03AtanDown ^ 2) 2 3 q11EdgeS002G035082F03AtanH3 q11EdgeS002G035082F03AtanH2 q11EdgeS002G035082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fcf63a71961b76c1 : q11EdgeS002G035082F03AtanH1 = N3.frac (3210060787035808235364299303749063160169767037694253118963369165216421494650462396076844941396361) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G035082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F03AtanH1_exact : hsum (-q11EdgeS002G035082F03AtanDown ^ 2) 1 5 = q11EdgeS002G035082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G035082F03AtanDown = N3.frac (18847499379) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18847499379 : Int) * (18847499379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (355228232841405385641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F03AtanDown ^ 2) = (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) := pow_two q11EdgeS002G035082F03AtanDown
  have hBridge8 : (q11EdgeS002G035082F03AtanDown ^ 2) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F03AtanDown ^ 2)) = N3.frac (-355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F03AtanH1 = N3.frac (3210060787035808235364299303749063160169767037694253118963369165216421494650462396076844941396361) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fcf63a71961b76c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F03AtanH2 = N3.frac (2123954869350607658345058584727286644800386159087957033812479561817932213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a37939def2aad780
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-355228232841405385641 : Int) * (2123954869350607658345058584727286644800386159087957033812479561817932213 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-754488734874314412529603014996608227318853460393903613266292599154546608109685368708461553533 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F03AtanDown ^ 2)) * q11EdgeS002G035082F03AtanH2) = N3.frac (-754488734874314412529603014996608227318853460393903613266292599154546608109685368708461553533) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-754488734874314412529603014996608227318853460393903613266292599154546608109685368708461553533 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3210060787035808235364299303749063160169767037694253118963369165216421494650462396076844941396361 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082F03AtanDown ^ 2)) * q11EdgeS002G035082F03AtanH2)) = N3.frac (3210060787035808235364299303749063160169767037694253118963369165216421494650462396076844941396361) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3210060787035808235364299303749063160169767037694253118963369165216421494650462396076844941396361 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3210060787035808235364299303749063160169767037694253118963369165216421494650462396076844941396361 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082F03AtanDown ^ 2)) * q11EdgeS002G035082F03AtanH2)) = q11EdgeS002G035082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F03AtanDown ^ 2) 1 4 q11EdgeS002G035082F03AtanH2 q11EdgeS002G035082F03AtanH1 q11EdgeS002G035082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ab47f2d74a76b6b7 : q11EdgeS002G035082F03AtanH0 = N3.frac (970485331272262560752360076027824499947885386474259567272449247303836589120516918603289775421850861545258674623746928773) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G035082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F03AtanH0_exact : hsum (-q11EdgeS002G035082F03AtanDown ^ 2) 0 6 = q11EdgeS002G035082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G035082F03AtanDown = N3.frac (18847499379) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18847499379 : Int) * (18847499379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (355228232841405385641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F03AtanDown ^ 2) = (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) := pow_two q11EdgeS002G035082F03AtanDown
  have hBridge8 : (q11EdgeS002G035082F03AtanDown ^ 2) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F03AtanDown ^ 2)) = N3.frac (-355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F03AtanH0 = N3.frac (970485331272262560752360076027824499947885386474259567272449247303836589120516918603289775421850861545258674623746928773) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ab47f2d74a76b6b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F03AtanH1 = N3.frac (3210060787035808235364299303749063160169767037694253118963369165216421494650462396076844941396361) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fcf63a71961b76c1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-355228232841405385641 : Int) * (3210060787035808235364299303749063160169767037694253118963369165216421494650462396076844941396361 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-380101406897407038195472039714144209279389150009038625796702176777995329174350861957745098513459844216639057413017467 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F03AtanDown ^ 2)) * q11EdgeS002G035082F03AtanH1) = N3.frac (-380101406897407038195472039714144209279389150009038625796702176777995329174350861957745098513459844216639057413017467) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-380101406897407038195472039714144209279389150009038625796702176777995329174350861957745098513459844216639057413017467 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970485331272262560752360076027824499947885386474259567272449247303836589120516918603289775421850861545258674623746928773 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082F03AtanDown ^ 2)) * q11EdgeS002G035082F03AtanH1)) = N3.frac (970485331272262560752360076027824499947885386474259567272449247303836589120516918603289775421850861545258674623746928773) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970485331272262560752360076027824499947885386474259567272449247303836589120516918603289775421850861545258674623746928773 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970485331272262560752360076027824499947885386474259567272449247303836589120516918603289775421850861545258674623746928773 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082F03AtanDown ^ 2)) * q11EdgeS002G035082F03AtanH1)) = q11EdgeS002G035082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F03AtanDown ^ 2) 0 5 q11EdgeS002G035082F03AtanH1 q11EdgeS002G035082F03AtanH0 q11EdgeS002G035082F03AtanH1_exact hBridge33
theorem q11EdgeS002G035082F03AtanP0_exact : (q11EdgeS002G035082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G035082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G035082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3b24284c2a398fb3 : q11EdgeS002G035082F03AtanP1 = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G035082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F03AtanP1_exact : (q11EdgeS002G035082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G035082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G035082F03AtanP1 = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3b24284c2a398fb3
  have hBridge2 : q11EdgeS002G035082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082F03AtanDown = N3.frac (18847499379) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18847499379 : Int) * (18847499379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (355228232841405385641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F03AtanDown ^ 2) = (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) := pow_two q11EdgeS002G035082F03AtanDown
  have hBridge10 : (q11EdgeS002G035082F03AtanDown ^ 2) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (355228232841405385641 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (355228232841405385641 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F03AtanP0 * (q11EdgeS002G035082F03AtanDown ^ 2)) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (355228232841405385641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (355228232841405385641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F03AtanP0 * (q11EdgeS002G035082F03AtanDown ^ 2)) = q11EdgeS002G035082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F03AtanDown ^ 2) 0 q11EdgeS002G035082F03AtanP0 q11EdgeS002G035082F03AtanP1 q11EdgeS002G035082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8bc6e4c3d0dd45fb : q11EdgeS002G035082F03AtanP2 = N3.frac (126187097407627719781024256409679928980881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G035082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F03AtanP2_exact : (q11EdgeS002G035082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G035082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G035082F03AtanP2 = N3.frac (126187097407627719781024256409679928980881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8bc6e4c3d0dd45fb
  have hBridge2 : q11EdgeS002G035082F03AtanP1 = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3b24284c2a398fb3
  have hBridge3 : q11EdgeS002G035082F03AtanDown = N3.frac (18847499379) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18847499379 : Int) * (18847499379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (355228232841405385641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F03AtanDown ^ 2) = (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) := pow_two q11EdgeS002G035082F03AtanDown
  have hBridge10 : (q11EdgeS002G035082F03AtanDown ^ 2) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (355228232841405385641 : Int) * (355228232841405385641 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (126187097407627719781024256409679928980881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F03AtanP1 * (q11EdgeS002G035082F03AtanDown ^ 2)) = N3.frac (126187097407627719781024256409679928980881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126187097407627719781024256409679928980881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (126187097407627719781024256409679928980881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F03AtanP1 * (q11EdgeS002G035082F03AtanDown ^ 2)) = q11EdgeS002G035082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F03AtanDown ^ 2) 1 q11EdgeS002G035082F03AtanP1 q11EdgeS002G035082F03AtanP2 q11EdgeS002G035082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_21a4dc6eb252a1e4 : q11EdgeS002G035082F03AtanP3 = N3.frac (44825219619497881569188106690839467396125926161927669920929721) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G035082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F03AtanP3_exact : (q11EdgeS002G035082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G035082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G035082F03AtanP3 = N3.frac (44825219619497881569188106690839467396125926161927669920929721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_21a4dc6eb252a1e4
  have hBridge2 : q11EdgeS002G035082F03AtanP2 = N3.frac (126187097407627719781024256409679928980881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8bc6e4c3d0dd45fb
  have hBridge3 : q11EdgeS002G035082F03AtanDown = N3.frac (18847499379) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18847499379 : Int) * (18847499379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (355228232841405385641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F03AtanDown ^ 2) = (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) := pow_two q11EdgeS002G035082F03AtanDown
  have hBridge10 : (q11EdgeS002G035082F03AtanDown ^ 2) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126187097407627719781024256409679928980881 : Int) * (355228232841405385641 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (44825219619497881569188106690839467396125926161927669920929721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F03AtanP2 * (q11EdgeS002G035082F03AtanDown ^ 2)) = N3.frac (44825219619497881569188106690839467396125926161927669920929721) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44825219619497881569188106690839467396125926161927669920929721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (44825219619497881569188106690839467396125926161927669920929721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F03AtanP2 * (q11EdgeS002G035082F03AtanDown ^ 2)) = q11EdgeS002G035082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F03AtanDown ^ 2) 2 q11EdgeS002G035082F03AtanP2 q11EdgeS002G035082F03AtanP3 q11EdgeS002G035082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7195b25b0aa8a901 : q11EdgeS002G035082F03AtanP4 = N3.frac (15923183552162126397954211139719539732423890826324492909566486708851699875263536161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G035082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F03AtanP4_exact : (q11EdgeS002G035082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G035082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G035082F03AtanP4 = N3.frac (15923183552162126397954211139719539732423890826324492909566486708851699875263536161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7195b25b0aa8a901
  have hBridge2 : q11EdgeS002G035082F03AtanP3 = N3.frac (44825219619497881569188106690839467396125926161927669920929721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_21a4dc6eb252a1e4
  have hBridge3 : q11EdgeS002G035082F03AtanDown = N3.frac (18847499379) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18847499379 : Int) * (18847499379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (355228232841405385641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F03AtanDown ^ 2) = (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) := pow_two q11EdgeS002G035082F03AtanDown
  have hBridge10 : (q11EdgeS002G035082F03AtanDown ^ 2) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44825219619497881569188106690839467396125926161927669920929721 : Int) * (355228232841405385641 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (15923183552162126397954211139719539732423890826324492909566486708851699875263536161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F03AtanP3 * (q11EdgeS002G035082F03AtanDown ^ 2)) = N3.frac (15923183552162126397954211139719539732423890826324492909566486708851699875263536161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15923183552162126397954211139719539732423890826324492909566486708851699875263536161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (15923183552162126397954211139719539732423890826324492909566486708851699875263536161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F03AtanP3 * (q11EdgeS002G035082F03AtanDown ^ 2)) = q11EdgeS002G035082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F03AtanDown ^ 2) 3 q11EdgeS002G035082F03AtanP3 q11EdgeS002G035082F03AtanP4 q11EdgeS002G035082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bd37e4602e901d17 : q11EdgeS002G035082F03AtanP5 = N3.frac (5656364354443884335045205041342526332478349273939414486967081071214447984275351906364604592051553664201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G035082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F03AtanP5_exact : (q11EdgeS002G035082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G035082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G035082F03AtanP5 = N3.frac (5656364354443884335045205041342526332478349273939414486967081071214447984275351906364604592051553664201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bd37e4602e901d17
  have hBridge2 : q11EdgeS002G035082F03AtanP4 = N3.frac (15923183552162126397954211139719539732423890826324492909566486708851699875263536161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7195b25b0aa8a901
  have hBridge3 : q11EdgeS002G035082F03AtanDown = N3.frac (18847499379) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18847499379 : Int) * (18847499379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (355228232841405385641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F03AtanDown ^ 2) = (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) := pow_two q11EdgeS002G035082F03AtanDown
  have hBridge10 : (q11EdgeS002G035082F03AtanDown ^ 2) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15923183552162126397954211139719539732423890826324492909566486708851699875263536161 : Int) * (355228232841405385641 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5656364354443884335045205041342526332478349273939414486967081071214447984275351906364604592051553664201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F03AtanP4 * (q11EdgeS002G035082F03AtanDown ^ 2)) = N3.frac (5656364354443884335045205041342526332478349273939414486967081071214447984275351906364604592051553664201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5656364354443884335045205041342526332478349273939414486967081071214447984275351906364604592051553664201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5656364354443884335045205041342526332478349273939414486967081071214447984275351906364604592051553664201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F03AtanP4 * (q11EdgeS002G035082F03AtanDown ^ 2)) = q11EdgeS002G035082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F03AtanDown ^ 2) 4 q11EdgeS002G035082F03AtanP4 q11EdgeS002G035082F03AtanP5 q11EdgeS002G035082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_03b289549236d76c : q11EdgeS002G035082F03AtanP6 = N3.frac (2009300313936217806527466337936302134478453908012124737442588648804453467507401049295865611319249310114859916812249021137841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G035082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F03AtanP6_exact : (q11EdgeS002G035082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G035082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G035082F03AtanP6 = N3.frac (2009300313936217806527466337936302134478453908012124737442588648804453467507401049295865611319249310114859916812249021137841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_03b289549236d76c
  have hBridge2 : q11EdgeS002G035082F03AtanP5 = N3.frac (5656364354443884335045205041342526332478349273939414486967081071214447984275351906364604592051553664201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bd37e4602e901d17
  have hBridge3 : q11EdgeS002G035082F03AtanDown = N3.frac (18847499379) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18847499379 : Int) * (18847499379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (355228232841405385641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F03AtanDown ^ 2) = (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanDown) := pow_two q11EdgeS002G035082F03AtanDown
  have hBridge10 : (q11EdgeS002G035082F03AtanDown ^ 2) = N3.frac (355228232841405385641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5656364354443884335045205041342526332478349273939414486967081071214447984275351906364604592051553664201 : Int) * (355228232841405385641 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2009300313936217806527466337936302134478453908012124737442588648804453467507401049295865611319249310114859916812249021137841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F03AtanP5 * (q11EdgeS002G035082F03AtanDown ^ 2)) = N3.frac (2009300313936217806527466337936302134478453908012124737442588648804453467507401049295865611319249310114859916812249021137841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2009300313936217806527466337936302134478453908012124737442588648804453467507401049295865611319249310114859916812249021137841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2009300313936217806527466337936302134478453908012124737442588648804453467507401049295865611319249310114859916812249021137841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F03AtanP5 * (q11EdgeS002G035082F03AtanDown ^ 2)) = q11EdgeS002G035082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F03AtanDown ^ 2) 5 q11EdgeS002G035082F03AtanP5 q11EdgeS002G035082F03AtanP6 q11EdgeS002G035082F03AtanP5_exact hBridge19
def q11EdgeS002G035082F03AtanSeries : QI := ⟨((71866373018090376821894402278560681631034951934602798591904600143642155000605327001648832233891787291962247246737399755900999946118393899615615834186682109 : Rat) / (5005 * 2 ^ 507)), ((71866373019997646320577416024185237672071908713782695348350379943149164945346352409136927154253827995184305828789703858059890425618919346481413166708715779 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G035082F03AtanShifted : QI := ⟨((71866373018090376821894402278560681631034951934602798591904600143642155000605327001648832233891787291962247246737399755900999946118393899615615834186682109 : Rat) / (5005 * 2 ^ 507)), ((71866373019997646320577416024185237672071908713782695348350379943149164945346352409136927154253827995184305828789703858059890425618919346481413166708715779 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G035082F03AtanPositive : QI := ⟨((61458502992522890840064585154745404743239141725770784454263492072746716547750475022330354624149685664592928536347589760086386748330618133550771309814980160379750351920969 : Rat) / (95462799072265625 * 2 ^ 507)), ((61458502992559269118971757139243189885738363642275798155908887878132156517355232413645311874687662773308446521534941755522952351703152425129493730482434188719678443724983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G035082F03AtanValue : QI := ⟨((844714292653 : Rat) / 549755813888), ((422357146327 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_5ff7b159ab804d06 : q11EdgeS002G035082F03AtanSeries.lo = N3.frac (71866373018090376821894402278560681631034951934602798591904600143642155000605327001648832233891787291962247246737399755900999946118393899615615834186682109) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G035082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bce200de831d726f : q11EdgeS002G035082F03AtanSeries.hi = N3.frac (71866373019997646320577416024185237672071908713782695348350379943149164945346352409136927154253827995184305828789703858059890425618919346481413166708715779) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G035082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F03AtanSeries_exact : atser q11EdgeS002G035082F03AtanRatio = q11EdgeS002G035082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G035082F03AtanRatio q11EdgeS002G035082F03AtanDown q11EdgeS002G035082F03AtanUp q11EdgeS002G035082F03AtanH0 q11EdgeS002G035082F03AtanP6 q11EdgeS002G035082F03AtanSeries
    q11EdgeS002G035082F03AtanDown_exact q11EdgeS002G035082F03AtanUp_exact q11EdgeS002G035082F03AtanH0_exact q11EdgeS002G035082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F03AtanDown = N3.frac (18847499379) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G035082F03AtanUp = N3.frac (37694998759) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G035082F03AtanH0 = N3.frac (970485331272262560752360076027824499947885386474259567272449247303836589120516918603289775421850861545258674623746928773) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ab47f2d74a76b6b7
  have hBridge7 : q11EdgeS002G035082F03AtanP6 = N3.frac (2009300313936217806527466337936302134478453908012124737442588648804453467507401049295865611319249310114859916812249021137841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_03b289549236d76c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (18847499379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18847499379 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G035082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (18847499379 : Int) * (970485331272262560752360076027824499947885386474259567272449247303836589120516918603289775421850861545258674623746928773 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (18291221678482577893705056305718815049488755353936782193652295912368077537766420779534497589620383576004877850365433298702274731967 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanH0) = N3.frac (18291221678482577893705056305718815049488755353936782193652295912368077537766420779534497589620383576004877850365433298702274731967) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18847499379 : Int) * (2009300313936217806527466337936302134478453908012124737442588648804453467507401049295865611319249310114859916812249021137841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (37870286419137370154135163950697858621139034520138644113419727606494385821280137954507775496607006743136000700790855085488816120900739 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanP6) = N3.frac (37870286419137370154135163950697858621139034520138644113419727606494385821280137954507775496607006743136000700790855085488816120900739) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (37870286419137370154135163950697858621139034520138644113419727606494385821280137954507775496607006743136000700790855085488816120900739 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (37870286419137370154135163950697858621139034520138644113419727606494385821280137954507775496607006743136000700790855085488816120900739 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanP6) / (13 : Rat)) = N3.frac (37870286419137370154135163950697858621139034520138644113419727606494385821280137954507775496607006743136000700790855085488816120900739) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((18291221678482577893705056305718815049488755353936782193652295912368077537766420779534497589620383576004877850365433298702274731967 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (37870286419137370154135163950697858621139034520138644113419727606494385821280137954507775496607006743136000700790855085488816120900739 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (71866373018090376821894402278560681631034951934602798591904600143642155000605327001648832233891787291962247246737399755900999946118393899615615834186682109 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanH0) - ((q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanP6) / (13 : Rat))) = N3.frac (71866373018090376821894402278560681631034951934602798591904600143642155000605327001648832233891787291962247246737399755900999946118393899615615834186682109) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((18291221678482577893705056305718815049488755353936782193652295912368077537766420779534497589620383576004877850365433298702274731967 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (37870286419137370154135163950697858621139034520138644113419727606494385821280137954507775496607006743136000700790855085488816120900739 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (71866373018090376851054522821296456649719028176640149730181656724148910967938517258649509316277493516933234379124794948115720485727352315442004247280251139 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanH0) + ((q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanP6) / (13 : Rat))) = N3.frac (71866373018090376851054522821296456649719028176640149730181656724148910967938517258649509316277493516933234379124794948115720485727352315442004247280251139) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((37694998759 : Int) * 549755813888 - (18847499379 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G035082F03AtanUp - q11EdgeS002G035082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((71866373018090376851054522821296456649719028176640149730181656724148910967938517258649509316277493516933234379124794948115720485727352315442004247280251139 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (71866373019997646320577416024185237672071908713782695348350379943149164945346352409136927154253827995184305828789703858059890425618919346481413166708715779 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanH0) + ((q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G035082F03AtanUp - q11EdgeS002G035082F03AtanDown)) = N3.frac (71866373019997646320577416024185237672071908713782695348350379943149164945346352409136927154253827995184305828789703858059890425618919346481413166708715779) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G035082F03AtanSeries.lo = N3.frac (71866373018090376821894402278560681631034951934602798591904600143642155000605327001648832233891787291962247246737399755900999946118393899615615834186682109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ff7b159ab804d06
  have hBridge52 : q11EdgeS002G035082F03AtanSeries.hi = N3.frac (71866373019997646320577416024185237672071908713782695348350379943149164945346352409136927154253827995184305828789703858059890425618919346481413166708715779) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bce200de831d726f
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (71866373018090376821894402278560681631034951934602798591904600143642155000605327001648832233891787291962247246737399755900999946118393899615615834186682109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (71866373018090376821894402278560681631034951934602798591904600143642155000605327001648832233891787291962247246737399755900999946118393899615615834186682109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanH0) - ((q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanP6) / (13 : Rat))) = q11EdgeS002G035082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (71866373019997646320577416024185237672071908713782695348350379943149164945346352409136927154253827995184305828789703858059890425618919346481413166708715779 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (71866373019997646320577416024185237672071908713782695348350379943149164945346352409136927154253827995184305828789703858059890425618919346481413166708715779 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanH0) + ((q11EdgeS002G035082F03AtanDown * q11EdgeS002G035082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G035082F03AtanUp - q11EdgeS002G035082F03AtanDown)) = q11EdgeS002G035082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_07405a39924387f7 : q11EdgeS002G035082F03AtanShifted.lo = N3.frac (71866373018090376821894402278560681631034951934602798591904600143642155000605327001648832233891787291962247246737399755900999946118393899615615834186682109) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G035082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd4478a45b8a203d : q11EdgeS002G035082F03AtanShifted.hi = N3.frac (71866373019997646320577416024185237672071908713782695348350379943149164945346352409136927154253827995184305828789703858059890425618919346481413166708715779) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G035082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F03AtanShifted_exact : atanS q11EdgeS002G035082F03AtanReduced = q11EdgeS002G035082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G035082F03AtanReduced q11EdgeS002G035082F03AtanRatio q11EdgeS002G035082F03AtanIndex q11EdgeS002G035082F03AtanSeries q11EdgeS002G035082F03AtanShifted
    q11EdgeS002G035082F03AtanIndex_exact q11EdgeS002G035082F03AtanRatio_exact q11EdgeS002G035082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F03AtanSeries.lo = N3.frac (71866373018090376821894402278560681631034951934602798591904600143642155000605327001648832233891787291962247246737399755900999946118393899615615834186682109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ff7b159ab804d06
  have hBridge5 : q11EdgeS002G035082F03AtanSeries.hi = N3.frac (71866373019997646320577416024185237672071908713782695348350379943149164945346352409136927154253827995184305828789703858059890425618919346481413166708715779) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bce200de831d726f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (71866373018090376821894402278560681631034951934602798591904600143642155000605327001648832233891787291962247246737399755900999946118393899615615834186682109 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (71866373018090376821894402278560681631034951934602798591904600143642155000605327001648832233891787291962247246737399755900999946118393899615615834186682109 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G035082F03AtanSeries.lo) = N3.frac (71866373018090376821894402278560681631034951934602798591904600143642155000605327001648832233891787291962247246737399755900999946118393899615615834186682109) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (71866373019997646320577416024185237672071908713782695348350379943149164945346352409136927154253827995184305828789703858059890425618919346481413166708715779 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (71866373019997646320577416024185237672071908713782695348350379943149164945346352409136927154253827995184305828789703858059890425618919346481413166708715779 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G035082F03AtanSeries.hi) = N3.frac (71866373019997646320577416024185237672071908713782695348350379943149164945346352409136927154253827995184305828789703858059890425618919346481413166708715779) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G035082F03AtanShifted.lo = N3.frac (71866373018090376821894402278560681631034951934602798591904600143642155000605327001648832233891787291962247246737399755900999946118393899615615834186682109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_07405a39924387f7
  have hBridge17 : q11EdgeS002G035082F03AtanShifted.hi = N3.frac (71866373019997646320577416024185237672071908713782695348350379943149164945346352409136927154253827995184305828789703858059890425618919346481413166708715779) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd4478a45b8a203d
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (71866373018090376821894402278560681631034951934602798591904600143642155000605327001648832233891787291962247246737399755900999946118393899615615834186682109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (71866373018090376821894402278560681631034951934602798591904600143642155000605327001648832233891787291962247246737399755900999946118393899615615834186682109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G035082F03AtanSeries.lo) = q11EdgeS002G035082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (71866373019997646320577416024185237672071908713782695348350379943149164945346352409136927154253827995184305828789703858059890425618919346481413166708715779 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (71866373019997646320577416024185237672071908713782695348350379943149164945346352409136927154253827995184305828789703858059890425618919346481413166708715779 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G035082F03AtanSeries.hi) = q11EdgeS002G035082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G035082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4f63f3e91e970f28 : q11EdgeS002G035082F03AtanPositive.lo = N3.frac (61458502992522890840064585154745404743239141725770784454263492072746716547750475022330354624149685664592928536347589760086386748330618133550771309814980160379750351920969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G035082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5289bf07c335e707 : q11EdgeS002G035082F03AtanPositive.hi = N3.frac (61458502992559269118971757139243189885738363642275798155908887878132156517355232413645311874687662773308446521534941755522952351703152425129493730482434188719678443724983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G035082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F03AtanPositive_exact : atanP q11EdgeS002G035082F03AtanMagnitude = q11EdgeS002G035082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G035082F03AtanMagnitude q11EdgeS002G035082F03AtanReduced q11EdgeS002G035082F03AtanShifted q11EdgeS002G035082F03AtanPositive
    q11EdgeS002G035082F03AtanReduced_exact q11EdgeS002G035082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F03AtanMagnitude = N3.frac (9888044102747045006767) (338995787550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (338995787550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338995787549999999999 rfl
  have hInt7 : (1 : Int) * 338995787550000000000 < (9888044102747045006767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9549048315197045006766 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G035082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G035082F03AtanShifted.lo = N3.frac (71866373018090376821894402278560681631034951934602798591904600143642155000605327001648832233891787291962247246737399755900999946118393899615615834186682109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_07405a39924387f7
  have hBridge24 : q11EdgeS002G035082F03AtanShifted.hi = N3.frac (71866373019997646320577416024185237672071908713782695348350379943149164945346352409136927154253827995184305828789703858059890425618919346481413166708715779) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd4478a45b8a203d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (71866373019997646320577416024185237672071908713782695348350379943149164945346352409136927154253827995184305828789703858059890425618919346481413166708715779 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61458502992522890840064585154745404743239141725770784454263492072746716547750475022330354624149685664592928536347589760086386748330618133550771309814980160379750351920969 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082F03AtanShifted.hi) = N3.frac (61458502992522890840064585154745404743239141725770784454263492072746716547750475022330354624149685664592928536347589760086386748330618133550771309814980160379750351920969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (71866373018090376821894402278560681631034951934602798591904600143642155000605327001648832233891787291962247246737399755900999946118393899615615834186682109 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61458502992559269118971757139243189885738363642275798155908887878132156517355232413645311874687662773308446521534941755522952351703152425129493730482434188719678443724983 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082F03AtanShifted.lo) = N3.frac (61458502992559269118971757139243189885738363642275798155908887878132156517355232413645311874687662773308446521534941755522952351703152425129493730482434188719678443724983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G035082F03AtanPositive.lo = N3.frac (61458502992522890840064585154745404743239141725770784454263492072746716547750475022330354624149685664592928536347589760086386748330618133550771309814980160379750351920969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f63f3e91e970f28
  have hBridge46 : q11EdgeS002G035082F03AtanPositive.hi = N3.frac (61458502992559269118971757139243189885738363642275798155908887878132156517355232413645311874687662773308446521534941755522952351703152425129493730482434188719678443724983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5289bf07c335e707
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61458502992522890840064585154745404743239141725770784454263492072746716547750475022330354624149685664592928536347589760086386748330618133550771309814980160379750351920969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61458502992522890840064585154745404743239141725770784454263492072746716547750475022330354624149685664592928536347589760086386748330618133550771309814980160379750351920969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082F03AtanShifted.hi) = q11EdgeS002G035082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61458502992559269118971757139243189885738363642275798155908887878132156517355232413645311874687662773308446521534941755522952351703152425129493730482434188719678443724983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61458502992559269118971757139243189885738363642275798155908887878132156517355232413645311874687662773308446521534941755522952351703152425129493730482434188719678443724983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082F03AtanShifted.lo) = q11EdgeS002G035082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G035082F03AtanValue_exact : atanI q11EdgeS002G035082F03AtanArgument = q11EdgeS002G035082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G035082F03AtanArgument q11EdgeS002G035082F03AtanMagnitude q11EdgeS002G035082F03AtanPositive q11EdgeS002G035082F03AtanValue
    q11EdgeS002G035082F03AtanMagnitude_exact q11EdgeS002G035082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F03AtanArgument = N3.frac (9888044102747045006767) (338995787550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (338995787550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338995787549999999999 rfl
  have hInt7 : (0 : Int) * 338995787550000000000 ≤ (9888044102747045006767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9888044102747045006767 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G035082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082F03AtanPositive.lo = N3.frac (61458502992522890840064585154745404743239141725770784454263492072746716547750475022330354624149685664592928536347589760086386748330618133550771309814980160379750351920969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f63f3e91e970f28
  have hBridge10 : q11EdgeS002G035082F03AtanPositive.hi = N3.frac (61458502992559269118971757139243189885738363642275798155908887878132156517355232413645311874687662773308446521534941755522952351703152425129493730482434188719678443724983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5289bf07c335e707
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1689428585306 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61458502992522890840064585154745404743239141725770784454263492072746716547750475022330354624149685664592928536347589760086386748330618133550771309814980160379750351920969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20921036079084435850784603081730054595249138907297118458833624119266151979775521339521640393785143053557422256942151368643403125096951844606878522128051749133473697234944 rfl
  have hInt13 : (61458502992522890840064585154745404743239141725770784454263492072746716547750475022330354624149685664592928536347589760086386748330618133550771309814980160379750351920969 : Int) * 1099511627776 < ((1689428585306 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19077303746404309411461525904163826647046499375040623902894582173021811035374371597955817643546766874519208246130207409191392697686633097365556244924748250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G035082F03AtanPositive.lo) = N3.frac (1689428585306) 1099511627776 := root129_rdn_cert (1689428585306 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1689428585308 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61458502992559269118971757139243189885738363642275798155908887878132156517355232413645311874687662773308446521534941755522952351703152425129493730482434188719678443724983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20921036910509685664482453991863779582835476586271727612253025897036951642901680036908844866478529529830040583409762905955381566413464497173846840758023023354471207927807 rfl
  have hInt17 : (61458502992559269118971757139243189885738363642275798155908887878132156517355232413645311874687662773308446521534941755522952351703152425129493730482434188719678443724983 : Int) * 1099511627776 ≤ (1689428585308 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19077302914979059597763674994030101659460161696066014749475180395251011372248212900568613170853380398246589919662595871879414256370120444798587926294776976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G035082F03AtanPositive.hi) = N3.frac (1689428585308) 1099511627776 := root129_rup_cert (1689428585308 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G035082F03AtanValue.lo = N3.frac (844714292653) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G035082F03AtanValue.hi = N3.frac (422357146327) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1689428585306 : Int) * 549755813888 = (844714292653 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G035082F03AtanPositive.lo) = q11EdgeS002G035082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1689428585308 : Int) * 274877906944 = (422357146327 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G035082F03AtanPositive.hi) = q11EdgeS002G035082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G035082F03 : EV := ⟨⟨((5345399160087 : Rat) / 1099511627776), ((5345399160095 : Rat) / 1099511627776)⟩, ⟨((243710883175 : Rat) / 137438953472), ((1949687065401 : Rat) / 1099511627776)⟩, ⟨((844714292653 : Rat) / 549755813888), ((422357146327 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G035082F03AtU_exact : edge q11EdgeS002G035082F03U q11EdgeS002G035082Y = q11EdgeS002G035082F03 := by
  refine q11Edge082_exact q11EdgeS002G035082F03U q11EdgeS002G035082Y q11EdgeS002G035082F03LogArgument q11EdgeS002G035082F03AtanArgument q11EdgeS002G035082F03LogValue q11EdgeS002G035082F03AtanValue q11EdgeS002G035082F03
    q11EdgeS002G035082F03LogArgument_exact q11EdgeS002G035082F03AtanArgument_exact q11EdgeS002G035082F03LogValue_exact q11EdgeS002G035082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F03U = N3.frac (29664132308241135020301) (5039444834987502245000) := rfl
  have hBridge5 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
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
  have hInt17 : 0 < (5039444834987502245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5039444834987502244999 rfl
  have hInt18 : (0 : Int) * 5039444834987502245000 ≤ (29664132308241135020301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29664132308241135020301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G035082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007888966997500449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007888966997500448 rfl
  have hInt22 : (0 : Int) * 1007888966997500449 ≤ (203397472530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203397472530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G035082F03LogValue.lo = N3.frac (243710883175) (68719476736) := rfl
  have hBridge25 : q11EdgeS002G035082F03LogValue.hi = N3.frac (1949687065401) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (243710883175 : Int) * (137438953472 : Int) = (243710883175 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F03LogValue.lo) = N3.frac (243710883175) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1949687065401 : Int) * (1099511627776 : Int) = (1949687065401 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F03LogValue.hi) = N3.frac (1949687065401) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G035082F03AtanValue.lo = N3.frac (844714292653) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G035082F03AtanValue.hi = N3.frac (422357146327) (274877906944) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((243710883175 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (106271929703 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F03LogValue.lo) - (1 : Rat)) = N3.frac (106271929703) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (692616024200558038752050544640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29664132308241135020301 : Int) * (106271929703 : Int) * (692616024200558038752050544640000 : Int) = (3152464583361893028450359349900603 : Int) * 5039444834987502245000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS002G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F03LogValue.lo) - (1 : Rat))) = N3.frac (3152464583361893028450359349900603) (692616024200558038752050544640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4328850151253487742200315904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (203397472530000000 : Int) * (844714292653 : Int) * (4328850151253487742200315904 : Int) = (1342287126059273033766328125 : Int) * 1007888966997500449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G035082Y * q11EdgeS002G035082F03AtanValue.lo) = N3.frac (1342287126059273033766328125) (4328850151253487742200315904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (692616024200558038752050544640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4328850151253487742200315904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (692616024200558038752050544640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3152464583361893028450359349900603 : Int) * 4328850151253487742200315904 + (1342287126059273033766328125 : Int) * 692616024200558038752050544640000) * (692616024200558038752050544640000 : Int) = (3367230523531376713852971849900603 : Int) * 692616024200558038752050544640000 * 4328850151253487742200315904 := rfl
  have hBridge57 : ((q11EdgeS002G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F03AtanValue.lo)) = N3.frac (3367230523531376713852971849900603) (692616024200558038752050544640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1949687065401 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (850175437625 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F03LogValue.hi) - (1 : Rat)) = N3.frac (850175437625) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (44327425548835714480131234856960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29664132308241135020301 : Int) * (850175437625 : Int) * (44327425548835714480131234856960 : Int) = (201757733335398466879288927473801 : Int) * 5039444834987502245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F03LogValue.hi) - (1 : Rat))) = N3.frac (201757733335398466879288927473801) (44327425548835714480131234856960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2164425075626743871100157952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (203397472530000000 : Int) * (422357146327 : Int) * (2164425075626743871100157952 : Int) = (671143563030431038260234375 : Int) * 1007888966997500449 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G035082Y * q11EdgeS002G035082F03AtanValue.hi) = N3.frac (671143563030431038260234375) (2164425075626743871100157952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (44327425548835714480131234856960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2164425075626743871100157952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (44327425548835714480131234856960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((201757733335398466879288927473801 : Int) * 2164425075626743871100157952 + (671143563030431038260234375 : Int) * 44327425548835714480131234856960) * (44327425548835714480131234856960 : Int) = (215502753506261694542858527473801 : Int) * 44327425548835714480131234856960 * 2164425075626743871100157952 := rfl
  have hBridge77 : ((q11EdgeS002G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F03AtanValue.hi)) = N3.frac (215502753506261694542858527473801) (44327425548835714480131234856960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (692616024200558038752050544640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5345399160087 : Int) * 692616024200558038752050544640000 ≤ (3367230523531376713852971849900603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556476476835868451691048550268928 rfl
  have hInt80 : (3367230523531376713852971849900603 : Int) * 1099511627776 < ((5345399160087 : Int)+1) * 692616024200558038752050544640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136139547364689587061001994371071 rfl
  have hBridge81 : (rdn ((q11EdgeS002G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F03AtanValue.lo))) = N3.frac (5345399160087) 1099511627776 := root129_rdn_cert (5345399160087 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (44327425548835714480131234856960 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5345399160095 : Int)-1) * 44327425548835714480131234856960 < (215502753506261694542858527473801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4142013770579083512314473742335 rfl
  have hInt84 : (215502753506261694542858527473801 : Int) * 1099511627776 ≤ (5345399160095 : Int) * 44327425548835714480131234856960 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40185411778256630967816761114624 rfl
  have hBridge85 : (rup ((q11EdgeS002G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F03AtanValue.hi))) = N3.frac (5345399160095) 1099511627776 := root129_rup_cert (5345399160095 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G035082F03.g.lo = N3.frac (5345399160087) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5345399160087 : Int) * 1099511627776 = (5345399160087 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F03AtanValue.lo))) = q11EdgeS002G035082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G035082F03.g.hi = N3.frac (5345399160095) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5345399160095 : Int) * 1099511627776 = (5345399160095 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F03AtanValue.hi))) = q11EdgeS002G035082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G035082F03.l.lo = N3.frac (243710883175) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (243710883175 : Int) * 137438953472 = (243710883175 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F03LogValue.lo) = q11EdgeS002G035082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G035082F03.l.hi = N3.frac (1949687065401) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1949687065401 : Int) * 1099511627776 = (1949687065401 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F03LogValue.hi) = q11EdgeS002G035082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G035082F03.a.lo = N3.frac (844714292653) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (844714292653 : Int) * 549755813888 = (844714292653 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G035082F03AtanValue.lo = q11EdgeS002G035082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G035082F03.a.hi = N3.frac (422357146327) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (422357146327 : Int) * 274877906944 = (422357146327 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G035082F03AtanValue.hi = q11EdgeS002G035082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G035082F03_exact : edge (q11EdgeS002G035082X + frequencyEdge 3) q11EdgeS002G035082Y = q11EdgeS002G035082F03 := by
  rw [q11EdgeS002G035082F03U_exact]
  exact q11EdgeS002G035082F03AtU_exact

end Li2Lean.P0.Q11Data
end
