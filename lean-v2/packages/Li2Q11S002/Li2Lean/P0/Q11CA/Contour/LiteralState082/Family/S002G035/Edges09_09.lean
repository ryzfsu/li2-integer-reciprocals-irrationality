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
def q11EdgeS002G035082F00U : Rat := ((14545797803278628285301 : Rat) / 5039444834987502245000)
def q11EdgeS002G035082F00LogArgument : Rat := ((212614497029655170824470019708775775452660601 : Rat) / 25396004244882213731232465343880040025000000)
def q11EdgeS002G035082F00AtanArgument : Rat := ((692657038251363251681 : Rat) / 48427969650000000000)
theorem q11EdgeS002G035082F00U_exact : q11EdgeS002G035082X + frequencyEdge 0 = q11EdgeS002G035082F00U := by
  have hBridge1 : q11EdgeS002G035082X = N3.frac (12026075385784877162801) (5039444834987502245000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026075385784877162801 : Int) * 2 + (1 : Int) * 5039444834987502245000) * (5039444834987502245000 : Int) = (14545797803278628285301 : Int) * 5039444834987502245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G035082X + frequencyEdge 0) = N3.frac (14545797803278628285301) (5039444834987502245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G035082F00U = N3.frac (14545797803278628285301) (5039444834987502245000) := rfl
  have hInt9 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14545797803278628285301 : Int) * 5039444834987502245000 = (14545797803278628285301 : Int) * 5039444834987502245000 := rfl
  have hBridge12 : (q11EdgeS002G035082X + frequencyEdge 0) = q11EdgeS002G035082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G035082F00LogArgument_exact : q11EdgeS002G035082F00U ^ 2 + q11EdgeS002G035082Y ^ 2 = q11EdgeS002G035082F00LogArgument := by
  have hBridge1 : q11EdgeS002G035082F00U = N3.frac (14545797803278628285301) (5039444834987502245000) := rfl
  have hInt2 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14545797803278628285301 : Int) * (14545797803278628285301 : Int) * (25396004244882213731232465343880040025000000 : Int) = (211580233733865368209447519708775775452660601 : Int) * 5039444834987502245000 * 5039444834987502245000 := rfl
  have hBridge6 : (q11EdgeS002G035082F00U * q11EdgeS002G035082F00U) = N3.frac (211580233733865368209447519708775775452660601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F00U ^ 2) = (q11EdgeS002G035082F00U * q11EdgeS002G035082F00U) := pow_two q11EdgeS002G035082F00U
  have hBridge8 : (q11EdgeS002G035082F00U ^ 2) = N3.frac (211580233733865368209447519708775775452660601) (25396004244882213731232465343880040025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211580233733865368209447519708775775452660601 : Int) * 1015840169795288549249298613755201601 + (41370531831592104600900000000000000 : Int) * 25396004244882213731232465343880040025000000) * (25396004244882213731232465343880040025000000 : Int) = (212614497029655170824470019708775775452660601 : Int) * 25396004244882213731232465343880040025000000 * 1015840169795288549249298613755201601 := rfl
  have hBridge21 : ((q11EdgeS002G035082F00U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = N3.frac (212614497029655170824470019708775775452660601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G035082F00LogArgument = N3.frac (212614497029655170824470019708775775452660601) (25396004244882213731232465343880040025000000) := rfl
  have hInt23 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212614497029655170824470019708775775452660601 : Int) * 25396004244882213731232465343880040025000000 = (212614497029655170824470019708775775452660601 : Int) * 25396004244882213731232465343880040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G035082F00U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = q11EdgeS002G035082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G035082F00AtanArgument_exact : q11EdgeS002G035082F00U / q11EdgeS002G035082Y = q11EdgeS002G035082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G035082F00U = N3.frac (14545797803278628285301) (5039444834987502245000) := rfl
  have hBridge2 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48427969650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (203397472530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14545797803278628285301 : Int) * 1007888966997500449 * (48427969650000000000 : Int) = (692657038251363251681 : Int) * 5039444834987502245000 * (203397472530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G035082F00U / q11EdgeS002G035082Y) = N3.frac (692657038251363251681) (48427969650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G035082F00AtanArgument = N3.frac (692657038251363251681) (48427969650000000000) := rfl
  have hInt10 : (48427969650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (48427969650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (692657038251363251681 : Int) * 48427969650000000000 = (692657038251363251681 : Int) * 48427969650000000000 := rfl
  have hBridge13 : (q11EdgeS002G035082F00U / q11EdgeS002G035082Y) = q11EdgeS002G035082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G035082F00LogK : Int := 3
def q11EdgeS002G035082F00LogDown : Rat := ((143829289457 : Rat) / 137438953472)
def q11EdgeS002G035082F00LogUp : Rat := ((1150634315657 : Rat) / 1099511627776)
def q11EdgeS002G035082F00LogY : Rat := ((6390335985 : Rat) / 281268242929)
theorem q11EdgeS002G035082F00LogK_exact : logRed q11EdgeS002G035082F00LogArgument = q11EdgeS002G035082F00LogK := by
  have hBridge1 : q11EdgeS002G035082F00LogArgument = N3.frac (212614497029655170824470019708775775452660601) (25396004244882213731232465343880040025000000) := rfl
  have hInt2 : (25396004244882213731232465343880040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3269848324231103236554490305732949198699401 : Int) * 212614497029655170824470019708775775452660601 + (-27375060663716676870210117799835749513506971 : Int) * 25396004244882213731232465343880040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G035082F00LogArgument.num = (212614497029655170824470019708775775452660601 : Int) ∧ q11EdgeS002G035082F00LogArgument.den = (25396004244882213731232465343880040025000000 : Nat) := N3.canonical hInt2 (3269848324231103236554490305732949198699401) (-27375060663716676870210117799835749513506971) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 212614497029655170824470019708775775452660601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (212614497029655170824470019708775775452660601 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 212614497029655170824470019708775775452660601 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25396004244882213731232465343880040025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25396004244882213731232465343880040025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25396004244882213731232465343880040025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (203168033959057709849859722751040320200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212614497029655170824470019708775775452660601 : Int) * 1 * (203168033959057709849859722751040320200000000 : Int) = (212614497029655170824470019708775775452660601 : Int) * 25396004244882213731232465343880040025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G035082F00LogArgument / pow2z (3 : Int)) = N3.frac (212614497029655170824470019708775775452660601) (203168033959057709849859722751040320200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (203168033959057709849859722751040320200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203168033959057709849859722751040320199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (212614497029655170824470019708775775452660601 : Int) * 3 ≤ (4 : Int) * 203168033959057709849859722751040320200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174828644747265326926028831877833954442018197 rfl
  have hBridge42 : (q11EdgeS002G035082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (203168033959057709849859722751040320200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203168033959057709849859722751040320199999999 rfl
  have hInt45 : (2 : Int) * 203168033959057709849859722751040320200000000 ≤ (212614497029655170824470019708775775452660601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231507423170850092773690613624246685957981803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G035082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G035082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G035082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 212614497029655170824470019708775775452660601 : Int) - (Nat.log2 25396004244882213731232465343880040025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G035082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G035082F00LogDown_exact : rdn (q11EdgeS002G035082F00LogArgument / pow2z q11EdgeS002G035082F00LogK) = q11EdgeS002G035082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G035082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G035082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F00LogArgument = N3.frac (212614497029655170824470019708775775452660601) (25396004244882213731232465343880040025000000) := rfl
  have hInt10 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203168033959057709849859722751040320200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212614497029655170824470019708775775452660601 : Int) * 1 * (203168033959057709849859722751040320200000000 : Int) = (212614497029655170824470019708775775452660601 : Int) * 25396004244882213731232465343880040025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F00LogArgument / pow2z q11EdgeS002G035082F00LogK) = N3.frac (212614497029655170824470019708775775452660601) (203168033959057709849859722751040320200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203168033959057709849859722751040320200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1150634315656 : Int) * 203168033959057709849859722751040320200000000 ≤ (212614497029655170824470019708775775452660601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196337521484422747265681844761407584372453376 rfl
  have hInt18 : (212614497029655170824470019708775775452660601 : Int) * 1099511627776 < ((1150634315656 : Int)+1) * 203168033959057709849859722751040320200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6830512474634962584177877989632735827546623 rfl
  have hBridge19 : (rdn (q11EdgeS002G035082F00LogArgument / pow2z q11EdgeS002G035082F00LogK)) = N3.frac (1150634315656) 1099511627776 := root129_rdn_cert (1150634315656 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082F00LogDown = N3.frac (143829289457) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1150634315656 : Int) * 137438953472 = (143829289457 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G035082F00LogArgument / pow2z q11EdgeS002G035082F00LogK)) = q11EdgeS002G035082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082F00LogUp_exact : rup (q11EdgeS002G035082F00LogArgument / pow2z q11EdgeS002G035082F00LogK) = q11EdgeS002G035082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G035082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G035082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F00LogArgument = N3.frac (212614497029655170824470019708775775452660601) (25396004244882213731232465343880040025000000) := rfl
  have hInt10 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203168033959057709849859722751040320200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212614497029655170824470019708775775452660601 : Int) * 1 * (203168033959057709849859722751040320200000000 : Int) = (212614497029655170824470019708775775452660601 : Int) * 25396004244882213731232465343880040025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F00LogArgument / pow2z q11EdgeS002G035082F00LogK) = N3.frac (212614497029655170824470019708775775452660601) (203168033959057709849859722751040320200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203168033959057709849859722751040320200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1150634315657 : Int)-1) * 203168033959057709849859722751040320200000000 < (212614497029655170824470019708775775452660601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196337521484422747265681844761407584372453375 rfl
  have hInt18 : (212614497029655170824470019708775775452660601 : Int) * 1099511627776 ≤ (1150634315657 : Int) * 203168033959057709849859722751040320200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6830512474634962584177877989632735827546624 rfl
  have hBridge19 : (rup (q11EdgeS002G035082F00LogArgument / pow2z q11EdgeS002G035082F00LogK)) = N3.frac (1150634315657) 1099511627776 := root129_rup_cert (1150634315657 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082F00LogUp = N3.frac (1150634315657) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1150634315657 : Int) * 1099511627776 = (1150634315657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G035082F00LogArgument / pow2z q11EdgeS002G035082F00LogK)) = q11EdgeS002G035082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082F00LogY_exact : logCoordinate q11EdgeS002G035082F00LogDown = q11EdgeS002G035082F00LogY := by
  have hBridge1 : q11EdgeS002G035082F00LogDown = N3.frac (143829289457) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((143829289457 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (6390335985 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G035082F00LogDown - (1 : Rat)) = N3.frac (6390335985) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((143829289457 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (281268242929 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G035082F00LogDown + (1 : Rat)) = N3.frac (281268242929) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6390335985 : Int) * 137438953472 * (281268242929 : Int) = (6390335985 : Int) * 137438953472 * (281268242929 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G035082F00LogDown - (1 : Rat)) / (q11EdgeS002G035082F00LogDown + (1 : Rat))) = N3.frac (6390335985) (281268242929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G035082F00LogDown = ((q11EdgeS002G035082F00LogDown - (1 : Rat)) / (q11EdgeS002G035082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G035082F00LogDown = N3.frac (6390335985) (281268242929) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G035082F00LogY = N3.frac (6390335985) (281268242929) := rfl
  have hInt23 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6390335985 : Int) * 281268242929 = (6390335985 : Int) * 281268242929 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G035082F00LogDown = q11EdgeS002G035082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G035082F00LogH0 : Rat := ((21696005586110475857614978453196573004403207031657555549117211478730926287925046866389449699067893094099129460766932 : Rat) / 21692272016037095415677833850156237130073345901865529684190277320259202219281161657041378204050228132411193526858407)
def q11EdgeS002G035082F00LogH1 : Rat := ((274282548547652091654973358549984515328233586587322574489419434181336735465720222311749971047 : Rat) / 822592785282828163555761788858933500691185453900416984825787987501889459964578275489469976981)
def q11EdgeS002G035082F00LogH2 : Rat := ((3467228006369760223181940783852371900046978727682378119331075974135072 : Rat) / 17329747916654556900552495787903607388283138236583466326336044173407235)
def q11EdgeS002G035082F00LogH3 : Rat := ((6261194555090817691512702539747553451558934981 : Rat) / 43810765408286721481947004374311648965185437767)
def q11EdgeS002G035082F00LogH4 : Rat := ((79145236075458837888316 : Rat) / 712006420323302626491369)
def q11EdgeS002G035082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082F00LogP1 : Rat := ((40836394001185920225 : Rat) / 79111824480366958499041)
def q11EdgeS002G035082F00LogP2 : Rat := ((1667611075020093411122743706780064050625 : Rat) / 6258680772612388783135286339187378423597919681)
def q11EdgeS002G035082F00LogP3 : Rat := ((68099222900261746154712665428730868635920393834431611390625 : Rat) / 495135654761558768587214165368674496808089663902384752181029833525921)
def q11EdgeS002G035082F00LogP4 : Rat := ((2780926697529671614846034924796522400574277988455176205340668155577482562890625 : Rat) / 39171085013468007788369608993282547651961212090496046896466094642947117141170394070927141761)
def q11EdgeS002G035082F00LogP5 : Rat := ((113563018308738453969311826632405481658049592126589614741997738992267626847044124532166826650390625 : Rat) / 3098896002291013630811119121450891018581906557409361383455753902894171745611594522434482600578604018915884789551201)
def q11EdgeS002G035082F00LogP6 : Rat := ((4637504159619533829466059888018041841282949716719858929268351400994897038946072902071292815575167119205017246337890625 : Rat) / 245159316616157514467701641627839613185841283627901325347468633362513949855640799041402711401107722524265832203796814939606670878978898241)
theorem q11EdgeS002G035082F00LogH6_exact : hsum (q11EdgeS002G035082F00LogY ^ 2) 6 0 = q11EdgeS002G035082F00LogH6 := by
  have hBridge1 : q11EdgeS002G035082F00LogY = N3.frac (6390335985) (281268242929) := rfl
  have hInt2 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6390335985 : Int) * (6390335985 : Int) * (79111824480366958499041 : Int) = (40836394001185920225 : Int) * 281268242929 * 281268242929 := rfl
  have hBridge6 : (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) = N3.frac (40836394001185920225) (79111824480366958499041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F00LogY ^ 2) = (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) := pow_two q11EdgeS002G035082F00LogY
  have hBridge8 : (q11EdgeS002G035082F00LogY ^ 2) = N3.frac (40836394001185920225) (79111824480366958499041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G035082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G035082F00LogH5_exact : hsum (q11EdgeS002G035082F00LogY ^ 2) 5 1 = q11EdgeS002G035082F00LogH5 := by
  have hBridge1 : q11EdgeS002G035082F00LogY = N3.frac (6390335985) (281268242929) := rfl
  have hInt2 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6390335985 : Int) * (6390335985 : Int) * (79111824480366958499041 : Int) = (40836394001185920225 : Int) * 281268242929 * 281268242929 := rfl
  have hBridge6 : (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) = N3.frac (40836394001185920225) (79111824480366958499041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F00LogY ^ 2) = (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) := pow_two q11EdgeS002G035082F00LogY
  have hBridge8 : (q11EdgeS002G035082F00LogY ^ 2) = N3.frac (40836394001185920225) (79111824480366958499041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40836394001185920225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 79111824480366958499041 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G035082F00LogY ^ 2) * q11EdgeS002G035082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082F00LogY ^ 2) * q11EdgeS002G035082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082F00LogY ^ 2) * q11EdgeS002G035082F00LogH6)) = q11EdgeS002G035082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F00LogY ^ 2) 5 0 q11EdgeS002G035082F00LogH6 q11EdgeS002G035082F00LogH5 q11EdgeS002G035082F00LogH6_exact hBridge32
theorem q11EdgeS002G035082F00LogH4_exact : hsum (q11EdgeS002G035082F00LogY ^ 2) 4 2 = q11EdgeS002G035082F00LogH4 := by
  have hBridge1 : q11EdgeS002G035082F00LogY = N3.frac (6390335985) (281268242929) := rfl
  have hInt2 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6390335985 : Int) * (6390335985 : Int) * (79111824480366958499041 : Int) = (40836394001185920225 : Int) * 281268242929 * 281268242929 := rfl
  have hBridge6 : (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) = N3.frac (40836394001185920225) (79111824480366958499041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F00LogY ^ 2) = (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) := pow_two q11EdgeS002G035082F00LogY
  have hBridge8 : (q11EdgeS002G035082F00LogY ^ 2) = N3.frac (40836394001185920225) (79111824480366958499041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F00LogH4 = N3.frac (79145236075458837888316) (712006420323302626491369) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40836394001185920225 : Int) * (1 : Int) * (79111824480366958499041 : Int) = (3712399454653265475 : Int) * 79111824480366958499041 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G035082F00LogY ^ 2) * q11EdgeS002G035082F00LogH5) = N3.frac (3712399454653265475) (79111824480366958499041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (712006420323302626491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79111824480366958499041 + (3712399454653265475 : Int) * 9) * (712006420323302626491369 : Int) = (79145236075458837888316 : Int) * 9 * 79111824480366958499041 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082F00LogY ^ 2) * q11EdgeS002G035082F00LogH5)) = N3.frac (79145236075458837888316) (712006420323302626491369) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (712006420323302626491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (712006420323302626491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79145236075458837888316 : Int) * 712006420323302626491369 = (79145236075458837888316 : Int) * 712006420323302626491369 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082F00LogY ^ 2) * q11EdgeS002G035082F00LogH5)) = q11EdgeS002G035082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F00LogY ^ 2) 4 1 q11EdgeS002G035082F00LogH5 q11EdgeS002G035082F00LogH4 q11EdgeS002G035082F00LogH5_exact hBridge32
theorem q11EdgeS002G035082F00LogH3_exact : hsum (q11EdgeS002G035082F00LogY ^ 2) 3 3 = q11EdgeS002G035082F00LogH3 := by
  have hBridge1 : q11EdgeS002G035082F00LogY = N3.frac (6390335985) (281268242929) := rfl
  have hInt2 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6390335985 : Int) * (6390335985 : Int) * (79111824480366958499041 : Int) = (40836394001185920225 : Int) * 281268242929 * 281268242929 := rfl
  have hBridge6 : (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) = N3.frac (40836394001185920225) (79111824480366958499041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F00LogY ^ 2) = (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) := pow_two q11EdgeS002G035082F00LogY
  have hBridge8 : (q11EdgeS002G035082F00LogY ^ 2) = N3.frac (40836394001185920225) (79111824480366958499041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F00LogH3 = N3.frac (6261194555090817691512702539747553451558934981) (43810765408286721481947004374311648965185437767) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F00LogH4 = N3.frac (79145236075458837888316) (712006420323302626491369) := rfl
  have hInt19 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (712006420323302626491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6258680772612388783135286339187378423597919681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40836394001185920225 : Int) * (79145236075458837888316 : Int) * (6258680772612388783135286339187378423597919681 : Int) = (359111782632701196773742937167861137287900 : Int) * 79111824480366958499041 * 712006420323302626491369 := rfl
  have hBridge23 : ((q11EdgeS002G035082F00LogY ^ 2) * q11EdgeS002G035082F00LogH4) = N3.frac (359111782632701196773742937167861137287900) (6258680772612388783135286339187378423597919681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6258680772612388783135286339187378423597919681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43810765408286721481947004374311648965185437767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6258680772612388783135286339187378423597919681 + (359111782632701196773742937167861137287900 : Int) * 7) * (43810765408286721481947004374311648965185437767 : Int) = (6261194555090817691512702539747553451558934981 : Int) * 7 * 6258680772612388783135286339187378423597919681 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082F00LogY ^ 2) * q11EdgeS002G035082F00LogH4)) = N3.frac (6261194555090817691512702539747553451558934981) (43810765408286721481947004374311648965185437767) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43810765408286721481947004374311648965185437767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43810765408286721481947004374311648965185437767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6261194555090817691512702539747553451558934981 : Int) * 43810765408286721481947004374311648965185437767 = (6261194555090817691512702539747553451558934981 : Int) * 43810765408286721481947004374311648965185437767 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082F00LogY ^ 2) * q11EdgeS002G035082F00LogH4)) = q11EdgeS002G035082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F00LogY ^ 2) 3 2 q11EdgeS002G035082F00LogH4 q11EdgeS002G035082F00LogH3 q11EdgeS002G035082F00LogH4_exact hBridge32
theorem q11EdgeS002G035082F00LogH2_exact : hsum (q11EdgeS002G035082F00LogY ^ 2) 2 4 = q11EdgeS002G035082F00LogH2 := by
  have hBridge1 : q11EdgeS002G035082F00LogY = N3.frac (6390335985) (281268242929) := rfl
  have hInt2 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6390335985 : Int) * (6390335985 : Int) * (79111824480366958499041 : Int) = (40836394001185920225 : Int) * 281268242929 * 281268242929 := rfl
  have hBridge6 : (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) = N3.frac (40836394001185920225) (79111824480366958499041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F00LogY ^ 2) = (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) := pow_two q11EdgeS002G035082F00LogY
  have hBridge8 : (q11EdgeS002G035082F00LogY ^ 2) = N3.frac (40836394001185920225) (79111824480366958499041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F00LogH2 = N3.frac (3467228006369760223181940783852371900046978727682378119331075974135072) (17329747916654556900552495787903607388283138236583466326336044173407235) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F00LogH3 = N3.frac (6261194555090817691512702539747553451558934981) (43810765408286721481947004374311648965185437767) := rfl
  have hInt19 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43810765408286721481947004374311648965185437767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3465949583330911380110499157580721477656627647316693265267208834681447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40836394001185920225 : Int) * (6261194555090817691512702539747553451558934981 : Int) * (3465949583330911380110499157580721477656627647316693265267208834681447 : Int) = (255684607769768614288325254330084478070216073136970812773427890725 : Int) * 79111824480366958499041 * 43810765408286721481947004374311648965185437767 := rfl
  have hBridge23 : ((q11EdgeS002G035082F00LogY ^ 2) * q11EdgeS002G035082F00LogH3) = N3.frac (255684607769768614288325254330084478070216073136970812773427890725) (3465949583330911380110499157580721477656627647316693265267208834681447) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3465949583330911380110499157580721477656627647316693265267208834681447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17329747916654556900552495787903607388283138236583466326336044173407235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3465949583330911380110499157580721477656627647316693265267208834681447 + (255684607769768614288325254330084478070216073136970812773427890725 : Int) * 5) * (17329747916654556900552495787903607388283138236583466326336044173407235 : Int) = (3467228006369760223181940783852371900046978727682378119331075974135072 : Int) * 5 * 3465949583330911380110499157580721477656627647316693265267208834681447 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082F00LogY ^ 2) * q11EdgeS002G035082F00LogH3)) = N3.frac (3467228006369760223181940783852371900046978727682378119331075974135072) (17329747916654556900552495787903607388283138236583466326336044173407235) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17329747916654556900552495787903607388283138236583466326336044173407235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17329747916654556900552495787903607388283138236583466326336044173407235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3467228006369760223181940783852371900046978727682378119331075974135072 : Int) * 17329747916654556900552495787903607388283138236583466326336044173407235 = (3467228006369760223181940783852371900046978727682378119331075974135072 : Int) * 17329747916654556900552495787903607388283138236583466326336044173407235 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082F00LogY ^ 2) * q11EdgeS002G035082F00LogH3)) = q11EdgeS002G035082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F00LogY ^ 2) 2 3 q11EdgeS002G035082F00LogH3 q11EdgeS002G035082F00LogH2 q11EdgeS002G035082F00LogH3_exact hBridge32
theorem q11EdgeS002G035082F00LogH1_exact : hsum (q11EdgeS002G035082F00LogY ^ 2) 1 5 = q11EdgeS002G035082F00LogH1 := by
  have hBridge1 : q11EdgeS002G035082F00LogY = N3.frac (6390335985) (281268242929) := rfl
  have hInt2 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6390335985 : Int) * (6390335985 : Int) * (79111824480366958499041 : Int) = (40836394001185920225 : Int) * 281268242929 * 281268242929 := rfl
  have hBridge6 : (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) = N3.frac (40836394001185920225) (79111824480366958499041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F00LogY ^ 2) = (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) := pow_two q11EdgeS002G035082F00LogY
  have hBridge8 : (q11EdgeS002G035082F00LogY ^ 2) = N3.frac (40836394001185920225) (79111824480366958499041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F00LogH1 = N3.frac (274282548547652091654973358549984515328233586587322574489419434181336735465720222311749971047) (822592785282828163555761788858933500691185453900416984825787987501889459964578275489469976981) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F00LogH2 = N3.frac (3467228006369760223181940783852371900046978727682378119331075974135072) (17329747916654556900552495787903607388283138236583466326336044173407235) := rfl
  have hInt19 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17329747916654556900552495787903607388283138236583466326336044173407235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (274197595094276054518587262952977833563728484633472328275262662500629819988192758496489992327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40836394001185920225 : Int) * (3467228006369760223181940783852371900046978727682378119331075974135072 : Int) * (274197595094276054518587262952977833563728484633472328275262662500629819988192758496489992327 : Int) = (28317817792012378795365199002227254835033984616748738052257226902305159175821271753326240 : Int) * 79111824480366958499041 * 17329747916654556900552495787903607388283138236583466326336044173407235 := rfl
  have hBridge23 : ((q11EdgeS002G035082F00LogY ^ 2) * q11EdgeS002G035082F00LogH2) = N3.frac (28317817792012378795365199002227254835033984616748738052257226902305159175821271753326240) (274197595094276054518587262952977833563728484633472328275262662500629819988192758496489992327) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (274197595094276054518587262952977833563728484633472328275262662500629819988192758496489992327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (822592785282828163555761788858933500691185453900416984825787987501889459964578275489469976981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 274197595094276054518587262952977833563728484633472328275262662500629819988192758496489992327 + (28317817792012378795365199002227254835033984616748738052257226902305159175821271753326240 : Int) * 3) * (822592785282828163555761788858933500691185453900416984825787987501889459964578275489469976981 : Int) = (274282548547652091654973358549984515328233586587322574489419434181336735465720222311749971047 : Int) * 3 * 274197595094276054518587262952977833563728484633472328275262662500629819988192758496489992327 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082F00LogY ^ 2) * q11EdgeS002G035082F00LogH2)) = N3.frac (274282548547652091654973358549984515328233586587322574489419434181336735465720222311749971047) (822592785282828163555761788858933500691185453900416984825787987501889459964578275489469976981) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (822592785282828163555761788858933500691185453900416984825787987501889459964578275489469976981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (822592785282828163555761788858933500691185453900416984825787987501889459964578275489469976981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (274282548547652091654973358549984515328233586587322574489419434181336735465720222311749971047 : Int) * 822592785282828163555761788858933500691185453900416984825787987501889459964578275489469976981 = (274282548547652091654973358549984515328233586587322574489419434181336735465720222311749971047 : Int) * 822592785282828163555761788858933500691185453900416984825787987501889459964578275489469976981 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082F00LogY ^ 2) * q11EdgeS002G035082F00LogH2)) = q11EdgeS002G035082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F00LogY ^ 2) 1 4 q11EdgeS002G035082F00LogH2 q11EdgeS002G035082F00LogH1 q11EdgeS002G035082F00LogH2_exact hBridge32
theorem q11EdgeS002G035082F00LogH0_exact : hsum (q11EdgeS002G035082F00LogY ^ 2) 0 6 = q11EdgeS002G035082F00LogH0 := by
  have hBridge1 : q11EdgeS002G035082F00LogY = N3.frac (6390335985) (281268242929) := rfl
  have hInt2 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6390335985 : Int) * (6390335985 : Int) * (79111824480366958499041 : Int) = (40836394001185920225 : Int) * 281268242929 * 281268242929 := rfl
  have hBridge6 : (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) = N3.frac (40836394001185920225) (79111824480366958499041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F00LogY ^ 2) = (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) := pow_two q11EdgeS002G035082F00LogY
  have hBridge8 : (q11EdgeS002G035082F00LogY ^ 2) = N3.frac (40836394001185920225) (79111824480366958499041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F00LogH0 = N3.frac (21696005586110475857614978453196573004403207031657555549117211478730926287925046866389449699067893094099129460766932) (21692272016037095415677833850156237130073345901865529684190277320259202219281161657041378204050228132411193526858407) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F00LogH1 = N3.frac (274282548547652091654973358549984515328233586587322574489419434181336735465720222311749971047) (822592785282828163555761788858933500691185453900416984825787987501889459964578275489469976981) := rfl
  have hInt19 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (822592785282828163555761788858933500691185453900416984825787987501889459964578275489469976981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21692272016037095415677833850156237130073345901865529684190277320259202219281161657041378204050228132411193526858407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40836394001185920225 : Int) * (274282548547652091654973358549984515328233586587322574489419434181336735465720222311749971047 : Int) * (21692272016037095415677833850156237130073345901865529684190277320259202219281161657041378204050228132411193526858407 : Int) = (3733570073380441937144603040335874329861129792025864926934158471724068643885209348071495017664961687935933908525 : Int) * 79111824480366958499041 * 822592785282828163555761788858933500691185453900416984825787987501889459964578275489469976981 := rfl
  have hBridge23 : ((q11EdgeS002G035082F00LogY ^ 2) * q11EdgeS002G035082F00LogH1) = N3.frac (3733570073380441937144603040335874329861129792025864926934158471724068643885209348071495017664961687935933908525) (21692272016037095415677833850156237130073345901865529684190277320259202219281161657041378204050228132411193526858407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21692272016037095415677833850156237130073345901865529684190277320259202219281161657041378204050228132411193526858407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21692272016037095415677833850156237130073345901865529684190277320259202219281161657041378204050228132411193526858407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21692272016037095415677833850156237130073345901865529684190277320259202219281161657041378204050228132411193526858407 + (3733570073380441937144603040335874329861129792025864926934158471724068643885209348071495017664961687935933908525 : Int) * 1) * (21692272016037095415677833850156237130073345901865529684190277320259202219281161657041378204050228132411193526858407 : Int) = (21696005586110475857614978453196573004403207031657555549117211478730926287925046866389449699067893094099129460766932 : Int) * 1 * 21692272016037095415677833850156237130073345901865529684190277320259202219281161657041378204050228132411193526858407 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082F00LogY ^ 2) * q11EdgeS002G035082F00LogH1)) = N3.frac (21696005586110475857614978453196573004403207031657555549117211478730926287925046866389449699067893094099129460766932) (21692272016037095415677833850156237130073345901865529684190277320259202219281161657041378204050228132411193526858407) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21692272016037095415677833850156237130073345901865529684190277320259202219281161657041378204050228132411193526858407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21692272016037095415677833850156237130073345901865529684190277320259202219281161657041378204050228132411193526858407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21696005586110475857614978453196573004403207031657555549117211478730926287925046866389449699067893094099129460766932 : Int) * 21692272016037095415677833850156237130073345901865529684190277320259202219281161657041378204050228132411193526858407 = (21696005586110475857614978453196573004403207031657555549117211478730926287925046866389449699067893094099129460766932 : Int) * 21692272016037095415677833850156237130073345901865529684190277320259202219281161657041378204050228132411193526858407 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082F00LogY ^ 2) * q11EdgeS002G035082F00LogH1)) = q11EdgeS002G035082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F00LogY ^ 2) 0 5 q11EdgeS002G035082F00LogH1 q11EdgeS002G035082F00LogH0 q11EdgeS002G035082F00LogH1_exact hBridge32
theorem q11EdgeS002G035082F00LogP0_exact : (q11EdgeS002G035082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G035082F00LogP0 := by
  have hBridge1 : q11EdgeS002G035082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G035082F00LogP1_exact : (q11EdgeS002G035082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G035082F00LogP1 := by
  have hBridge1 : q11EdgeS002G035082F00LogP1 = N3.frac (40836394001185920225) (79111824480366958499041) := rfl
  have hBridge2 : q11EdgeS002G035082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082F00LogY = N3.frac (6390335985) (281268242929) := rfl
  have hInt4 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6390335985 : Int) * (6390335985 : Int) * (79111824480366958499041 : Int) = (40836394001185920225 : Int) * 281268242929 * 281268242929 := rfl
  have hBridge8 : (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) = N3.frac (40836394001185920225) (79111824480366958499041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F00LogY ^ 2) = (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) := pow_two q11EdgeS002G035082F00LogY
  have hBridge10 : (q11EdgeS002G035082F00LogY ^ 2) = N3.frac (40836394001185920225) (79111824480366958499041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40836394001185920225 : Int) * (79111824480366958499041 : Int) = (40836394001185920225 : Int) * 1 * 79111824480366958499041 := rfl
  have hBridge15 : (q11EdgeS002G035082F00LogP0 * (q11EdgeS002G035082F00LogY ^ 2)) = N3.frac (40836394001185920225) (79111824480366958499041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40836394001185920225 : Int) * 79111824480366958499041 = (40836394001185920225 : Int) * 79111824480366958499041 := rfl
  have hBridge19 : (q11EdgeS002G035082F00LogP0 * (q11EdgeS002G035082F00LogY ^ 2)) = q11EdgeS002G035082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F00LogY ^ 2) 0 q11EdgeS002G035082F00LogP0 q11EdgeS002G035082F00LogP1 q11EdgeS002G035082F00LogP0_exact hBridge19
theorem q11EdgeS002G035082F00LogP2_exact : (q11EdgeS002G035082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G035082F00LogP2 := by
  have hBridge1 : q11EdgeS002G035082F00LogP2 = N3.frac (1667611075020093411122743706780064050625) (6258680772612388783135286339187378423597919681) := rfl
  have hBridge2 : q11EdgeS002G035082F00LogP1 = N3.frac (40836394001185920225) (79111824480366958499041) := rfl
  have hBridge3 : q11EdgeS002G035082F00LogY = N3.frac (6390335985) (281268242929) := rfl
  have hInt4 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6390335985 : Int) * (6390335985 : Int) * (79111824480366958499041 : Int) = (40836394001185920225 : Int) * 281268242929 * 281268242929 := rfl
  have hBridge8 : (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) = N3.frac (40836394001185920225) (79111824480366958499041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F00LogY ^ 2) = (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) := pow_two q11EdgeS002G035082F00LogY
  have hBridge10 : (q11EdgeS002G035082F00LogY ^ 2) = N3.frac (40836394001185920225) (79111824480366958499041) := hBridge9.trans hBridge8
  have hInt11 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6258680772612388783135286339187378423597919681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40836394001185920225 : Int) * (40836394001185920225 : Int) * (6258680772612388783135286339187378423597919681 : Int) = (1667611075020093411122743706780064050625 : Int) * 79111824480366958499041 * 79111824480366958499041 := rfl
  have hBridge15 : (q11EdgeS002G035082F00LogP1 * (q11EdgeS002G035082F00LogY ^ 2)) = N3.frac (1667611075020093411122743706780064050625) (6258680772612388783135286339187378423597919681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6258680772612388783135286339187378423597919681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6258680772612388783135286339187378423597919681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1667611075020093411122743706780064050625 : Int) * 6258680772612388783135286339187378423597919681 = (1667611075020093411122743706780064050625 : Int) * 6258680772612388783135286339187378423597919681 := rfl
  have hBridge19 : (q11EdgeS002G035082F00LogP1 * (q11EdgeS002G035082F00LogY ^ 2)) = q11EdgeS002G035082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F00LogY ^ 2) 1 q11EdgeS002G035082F00LogP1 q11EdgeS002G035082F00LogP2 q11EdgeS002G035082F00LogP1_exact hBridge19
theorem q11EdgeS002G035082F00LogP3_exact : (q11EdgeS002G035082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G035082F00LogP3 := by
  have hBridge1 : q11EdgeS002G035082F00LogP3 = N3.frac (68099222900261746154712665428730868635920393834431611390625) (495135654761558768587214165368674496808089663902384752181029833525921) := rfl
  have hBridge2 : q11EdgeS002G035082F00LogP2 = N3.frac (1667611075020093411122743706780064050625) (6258680772612388783135286339187378423597919681) := rfl
  have hBridge3 : q11EdgeS002G035082F00LogY = N3.frac (6390335985) (281268242929) := rfl
  have hInt4 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6390335985 : Int) * (6390335985 : Int) * (79111824480366958499041 : Int) = (40836394001185920225 : Int) * 281268242929 * 281268242929 := rfl
  have hBridge8 : (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) = N3.frac (40836394001185920225) (79111824480366958499041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F00LogY ^ 2) = (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) := pow_two q11EdgeS002G035082F00LogY
  have hBridge10 : (q11EdgeS002G035082F00LogY ^ 2) = N3.frac (40836394001185920225) (79111824480366958499041) := hBridge9.trans hBridge8
  have hInt11 : (6258680772612388783135286339187378423597919681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (495135654761558768587214165368674496808089663902384752181029833525921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1667611075020093411122743706780064050625 : Int) * (40836394001185920225 : Int) * (495135654761558768587214165368674496808089663902384752181029833525921 : Int) = (68099222900261746154712665428730868635920393834431611390625 : Int) * 6258680772612388783135286339187378423597919681 * 79111824480366958499041 := rfl
  have hBridge15 : (q11EdgeS002G035082F00LogP2 * (q11EdgeS002G035082F00LogY ^ 2)) = N3.frac (68099222900261746154712665428730868635920393834431611390625) (495135654761558768587214165368674496808089663902384752181029833525921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (495135654761558768587214165368674496808089663902384752181029833525921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (495135654761558768587214165368674496808089663902384752181029833525921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68099222900261746154712665428730868635920393834431611390625 : Int) * 495135654761558768587214165368674496808089663902384752181029833525921 = (68099222900261746154712665428730868635920393834431611390625 : Int) * 495135654761558768587214165368674496808089663902384752181029833525921 := rfl
  have hBridge19 : (q11EdgeS002G035082F00LogP2 * (q11EdgeS002G035082F00LogY ^ 2)) = q11EdgeS002G035082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F00LogY ^ 2) 2 q11EdgeS002G035082F00LogP2 q11EdgeS002G035082F00LogP3 q11EdgeS002G035082F00LogP2_exact hBridge19
theorem q11EdgeS002G035082F00LogP4_exact : (q11EdgeS002G035082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G035082F00LogP4 := by
  have hBridge1 : q11EdgeS002G035082F00LogP4 = N3.frac (2780926697529671614846034924796522400574277988455176205340668155577482562890625) (39171085013468007788369608993282547651961212090496046896466094642947117141170394070927141761) := rfl
  have hBridge2 : q11EdgeS002G035082F00LogP3 = N3.frac (68099222900261746154712665428730868635920393834431611390625) (495135654761558768587214165368674496808089663902384752181029833525921) := rfl
  have hBridge3 : q11EdgeS002G035082F00LogY = N3.frac (6390335985) (281268242929) := rfl
  have hInt4 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6390335985 : Int) * (6390335985 : Int) * (79111824480366958499041 : Int) = (40836394001185920225 : Int) * 281268242929 * 281268242929 := rfl
  have hBridge8 : (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) = N3.frac (40836394001185920225) (79111824480366958499041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F00LogY ^ 2) = (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) := pow_two q11EdgeS002G035082F00LogY
  have hBridge10 : (q11EdgeS002G035082F00LogY ^ 2) = N3.frac (40836394001185920225) (79111824480366958499041) := hBridge9.trans hBridge8
  have hInt11 : (495135654761558768587214165368674496808089663902384752181029833525921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39171085013468007788369608993282547651961212090496046896466094642947117141170394070927141761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68099222900261746154712665428730868635920393834431611390625 : Int) * (40836394001185920225 : Int) * (39171085013468007788369608993282547651961212090496046896466094642947117141170394070927141761 : Int) = (2780926697529671614846034924796522400574277988455176205340668155577482562890625 : Int) * 495135654761558768587214165368674496808089663902384752181029833525921 * 79111824480366958499041 := rfl
  have hBridge15 : (q11EdgeS002G035082F00LogP3 * (q11EdgeS002G035082F00LogY ^ 2)) = N3.frac (2780926697529671614846034924796522400574277988455176205340668155577482562890625) (39171085013468007788369608993282547651961212090496046896466094642947117141170394070927141761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39171085013468007788369608993282547651961212090496046896466094642947117141170394070927141761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39171085013468007788369608993282547651961212090496046896466094642947117141170394070927141761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2780926697529671614846034924796522400574277988455176205340668155577482562890625 : Int) * 39171085013468007788369608993282547651961212090496046896466094642947117141170394070927141761 = (2780926697529671614846034924796522400574277988455176205340668155577482562890625 : Int) * 39171085013468007788369608993282547651961212090496046896466094642947117141170394070927141761 := rfl
  have hBridge19 : (q11EdgeS002G035082F00LogP3 * (q11EdgeS002G035082F00LogY ^ 2)) = q11EdgeS002G035082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F00LogY ^ 2) 3 q11EdgeS002G035082F00LogP3 q11EdgeS002G035082F00LogP4 q11EdgeS002G035082F00LogP3_exact hBridge19
theorem q11EdgeS002G035082F00LogP5_exact : (q11EdgeS002G035082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G035082F00LogP5 := by
  have hBridge1 : q11EdgeS002G035082F00LogP5 = N3.frac (113563018308738453969311826632405481658049592126589614741997738992267626847044124532166826650390625) (3098896002291013630811119121450891018581906557409361383455753902894171745611594522434482600578604018915884789551201) := rfl
  have hBridge2 : q11EdgeS002G035082F00LogP4 = N3.frac (2780926697529671614846034924796522400574277988455176205340668155577482562890625) (39171085013468007788369608993282547651961212090496046896466094642947117141170394070927141761) := rfl
  have hBridge3 : q11EdgeS002G035082F00LogY = N3.frac (6390335985) (281268242929) := rfl
  have hInt4 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6390335985 : Int) * (6390335985 : Int) * (79111824480366958499041 : Int) = (40836394001185920225 : Int) * 281268242929 * 281268242929 := rfl
  have hBridge8 : (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) = N3.frac (40836394001185920225) (79111824480366958499041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F00LogY ^ 2) = (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) := pow_two q11EdgeS002G035082F00LogY
  have hBridge10 : (q11EdgeS002G035082F00LogY ^ 2) = N3.frac (40836394001185920225) (79111824480366958499041) := hBridge9.trans hBridge8
  have hInt11 : (39171085013468007788369608993282547651961212090496046896466094642947117141170394070927141761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3098896002291013630811119121450891018581906557409361383455753902894171745611594522434482600578604018915884789551201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2780926697529671614846034924796522400574277988455176205340668155577482562890625 : Int) * (40836394001185920225 : Int) * (3098896002291013630811119121450891018581906557409361383455753902894171745611594522434482600578604018915884789551201 : Int) = (113563018308738453969311826632405481658049592126589614741997738992267626847044124532166826650390625 : Int) * 39171085013468007788369608993282547651961212090496046896466094642947117141170394070927141761 * 79111824480366958499041 := rfl
  have hBridge15 : (q11EdgeS002G035082F00LogP4 * (q11EdgeS002G035082F00LogY ^ 2)) = N3.frac (113563018308738453969311826632405481658049592126589614741997738992267626847044124532166826650390625) (3098896002291013630811119121450891018581906557409361383455753902894171745611594522434482600578604018915884789551201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3098896002291013630811119121450891018581906557409361383455753902894171745611594522434482600578604018915884789551201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3098896002291013630811119121450891018581906557409361383455753902894171745611594522434482600578604018915884789551201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113563018308738453969311826632405481658049592126589614741997738992267626847044124532166826650390625 : Int) * 3098896002291013630811119121450891018581906557409361383455753902894171745611594522434482600578604018915884789551201 = (113563018308738453969311826632405481658049592126589614741997738992267626847044124532166826650390625 : Int) * 3098896002291013630811119121450891018581906557409361383455753902894171745611594522434482600578604018915884789551201 := rfl
  have hBridge19 : (q11EdgeS002G035082F00LogP4 * (q11EdgeS002G035082F00LogY ^ 2)) = q11EdgeS002G035082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F00LogY ^ 2) 4 q11EdgeS002G035082F00LogP4 q11EdgeS002G035082F00LogP5 q11EdgeS002G035082F00LogP4_exact hBridge19
theorem q11EdgeS002G035082F00LogP6_exact : (q11EdgeS002G035082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G035082F00LogP6 := by
  have hBridge1 : q11EdgeS002G035082F00LogP6 = N3.frac (4637504159619533829466059888018041841282949716719858929268351400994897038946072902071292815575167119205017246337890625) (245159316616157514467701641627839613185841283627901325347468633362513949855640799041402711401107722524265832203796814939606670878978898241) := rfl
  have hBridge2 : q11EdgeS002G035082F00LogP5 = N3.frac (113563018308738453969311826632405481658049592126589614741997738992267626847044124532166826650390625) (3098896002291013630811119121450891018581906557409361383455753902894171745611594522434482600578604018915884789551201) := rfl
  have hBridge3 : q11EdgeS002G035082F00LogY = N3.frac (6390335985) (281268242929) := rfl
  have hInt4 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6390335985 : Int) * (6390335985 : Int) * (79111824480366958499041 : Int) = (40836394001185920225 : Int) * 281268242929 * 281268242929 := rfl
  have hBridge8 : (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) = N3.frac (40836394001185920225) (79111824480366958499041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F00LogY ^ 2) = (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) := pow_two q11EdgeS002G035082F00LogY
  have hBridge10 : (q11EdgeS002G035082F00LogY ^ 2) = N3.frac (40836394001185920225) (79111824480366958499041) := hBridge9.trans hBridge8
  have hInt11 : (3098896002291013630811119121450891018581906557409361383455753902894171745611594522434482600578604018915884789551201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (245159316616157514467701641627839613185841283627901325347468633362513949855640799041402711401107722524265832203796814939606670878978898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113563018308738453969311826632405481658049592126589614741997738992267626847044124532166826650390625 : Int) * (40836394001185920225 : Int) * (245159316616157514467701641627839613185841283627901325347468633362513949855640799041402711401107722524265832203796814939606670878978898241 : Int) = (4637504159619533829466059888018041841282949716719858929268351400994897038946072902071292815575167119205017246337890625 : Int) * 3098896002291013630811119121450891018581906557409361383455753902894171745611594522434482600578604018915884789551201 * 79111824480366958499041 := rfl
  have hBridge15 : (q11EdgeS002G035082F00LogP5 * (q11EdgeS002G035082F00LogY ^ 2)) = N3.frac (4637504159619533829466059888018041841282949716719858929268351400994897038946072902071292815575167119205017246337890625) (245159316616157514467701641627839613185841283627901325347468633362513949855640799041402711401107722524265832203796814939606670878978898241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (245159316616157514467701641627839613185841283627901325347468633362513949855640799041402711401107722524265832203796814939606670878978898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (245159316616157514467701641627839613185841283627901325347468633362513949855640799041402711401107722524265832203796814939606670878978898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4637504159619533829466059888018041841282949716719858929268351400994897038946072902071292815575167119205017246337890625 : Int) * 245159316616157514467701641627839613185841283627901325347468633362513949855640799041402711401107722524265832203796814939606670878978898241 = (4637504159619533829466059888018041841282949716719858929268351400994897038946072902071292815575167119205017246337890625 : Int) * 245159316616157514467701641627839613185841283627901325347468633362513949855640799041402711401107722524265832203796814939606670878978898241 := rfl
  have hBridge19 : (q11EdgeS002G035082F00LogP5 * (q11EdgeS002G035082F00LogY ^ 2)) = q11EdgeS002G035082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F00LogY ^ 2) 5 q11EdgeS002G035082F00LogP5 q11EdgeS002G035082F00LogP6 q11EdgeS002G035082F00LogP5_exact hBridge19
def q11EdgeS002G035082F00LogPositive : QI := ⟨((2336339948117 : Rat) / 1099511627776), ((2336339948119 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G035082F00LogPositive_exact : logPos q11EdgeS002G035082F00LogArgument q11EdgeS002G035082F00LogK = q11EdgeS002G035082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G035082F00LogArgument q11EdgeS002G035082F00LogK q11EdgeS002G035082F00LogDown q11EdgeS002G035082F00LogUp q11EdgeS002G035082F00LogY q11EdgeS002G035082F00LogH0 q11EdgeS002G035082F00LogP6 q11EdgeS002G035082F00LogPositive
    q11EdgeS002G035082F00LogDown_exact q11EdgeS002G035082F00LogUp_exact q11EdgeS002G035082F00LogY_exact q11EdgeS002G035082F00LogH0_exact q11EdgeS002G035082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F00LogDown = N3.frac (143829289457) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G035082F00LogUp = N3.frac (1150634315657) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G035082F00LogY = N3.frac (6390335985) (281268242929) := rfl
  have hBridge7 : q11EdgeS002G035082F00LogH0 = N3.frac (21696005586110475857614978453196573004403207031657555549117211478730926287925046866389449699067893094099129460766932) (21692272016037095415677833850156237130073345901865529684190277320259202219281161657041378204050228132411193526858407) := rfl
  have hBridge8 : q11EdgeS002G035082F00LogP6 = N3.frac (4637504159619533829466059888018041841282949716719858929268351400994897038946072902071292815575167119205017246337890625) (245159316616157514467701641627839613185841283627901325347468633362513949855640799041402711401107722524265832203796814939606670878978898241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (143829289457 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143829289456 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G035082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (281268242929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281268242928 rfl
  have hInt15 : (0 : Int) * 281268242929 ≤ (6390335985 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6390335985 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G035082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21692272016037095415677833850156237130073345901865529684190277320259202219281161657041378204050228132411193526858407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6101347235088670337252425206566243889705999626713760397504091571974544423060509704706034548101765298064901559431242706261954103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6390335985 : Int) * (21696005586110475857614978453196573004403207031657555549117211478730926287925046866389449699067893094099129460766932 : Int) * (6101347235088670337252425206566243889705999626713760397504091571974544423060509704706034548101765298064901559431242706261954103 : Int) = (138644765227682790058390733084461698748717377343806311422660151495389300390109897973099987436300978197354658150312571257648020 : Int) * 281268242929 * 21692272016037095415677833850156237130073345901865529684190277320259202219281161657041378204050228132411193526858407 := rfl
  have hBridge21 : (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogH0) = N3.frac (138644765227682790058390733084461698748717377343806311422660151495389300390109897973099987436300978197354658150312571257648020) (6101347235088670337252425206566243889705999626713760397504091571974544423060509704706034548101765298064901559431242706261954103) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6101347235088670337252425206566243889705999626713760397504091571974544423060509704706034548101765298064901559431242706261954103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6101347235088670337252425206566243889705999626713760397504091571974544423060509704706034548101765298064901559431242706261954103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (138644765227682790058390733084461698748717377343806311422660151495389300390109897973099987436300978197354658150312571257648020 : Int) * (6101347235088670337252425206566243889705999626713760397504091571974544423060509704706034548101765298064901559431242706261954103 : Int) = (277289530455365580116781466168923397497434754687612622845320302990778600780219795946199974872601956394709316300625142515296040 : Int) * 1 * 6101347235088670337252425206566243889705999626713760397504091571974544423060509704706034548101765298064901559431242706261954103 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogH0)) = N3.frac (277289530455365580116781466168923397497434754687612622845320302990778600780219795946199974872601956394709316300625142515296040) (6101347235088670337252425206566243889705999626713760397504091571974544423060509704706034548101765298064901559431242706261954103) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (245159316616157514467701641627839613185841283627901325347468633362513949855640799041402711401107722524265832203796814939606670878978898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (68955530222301018025830337461671291331004597786689740420272872903815207770147700745740928159286044858653127189671873980589745568497586709914358787889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6390335985 : Int) * (4637504159619533829466059888018041841282949716719858929268351400994897038946072902071292815575167119205017246337890625 : Int) * (68955530222301018025830337461671291331004597786689740420272872903815207770147700745740928159286044858653127189671873980589745568497586709914358787889 : Int) = (29635209711803890939361815838566763107586092141700470679827115679402855349347036140539563514841958914244606301818631929931640625 : Int) * 281268242929 * 245159316616157514467701641627839613185841283627901325347468633362513949855640799041402711401107722524265832203796814939606670878978898241 := rfl
  have hBridge31 : (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogP6) = N3.frac (29635209711803890939361815838566763107586092141700470679827115679402855349347036140539563514841958914244606301818631929931640625) (68955530222301018025830337461671291331004597786689740420272872903815207770147700745740928159286044858653127189671873980589745568497586709914358787889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (281268242929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (6390335985 : Int) * (6390335985 : Int) * (79111824480366958499041 : Int) = (40836394001185920225 : Int) * 281268242929 * 281268242929 := rfl
  have hBridge36 : (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) = N3.frac (40836394001185920225) (79111824480366958499041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G035082F00LogY ^ 2) = (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogY) := pow_two q11EdgeS002G035082F00LogY
  have hBridge38 : (q11EdgeS002G035082F00LogY ^ 2) = N3.frac (40836394001185920225) (79111824480366958499041) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 79111824480366958499041 - (40836394001185920225 : Int) * 1) * (79111824480366958499041 : Int) = (79070988086365772578816 : Int) * 1 * 79111824480366958499041 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G035082F00LogY ^ 2)) = N3.frac (79070988086365772578816) (79111824480366958499041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (68955530222301018025830337461671291331004597786689740420272872903815207770147700745740928159286044858653127189671873980589745568497586709914358787889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (79111824480366958499041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (68919936362353856986128338547812409081781327292925251697547839189702859770755406700661118488451542672387777421603684414420530857757263228840248868864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (79070988086365772578816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (29635209711803890939361815838566763107586092141700470679827115679402855349347036140539563514841958914244606301818631929931640625 : Int) * 79111824480366958499041 * (68919936362353856986128338547812409081781327292925251697547839189702859770755406700661118488451542672387777421603684414420530857757263228840248868864 : Int) = (29635209711803890939361815838566763107586092141700470679827115679402855349347036140539563514841958914244606301818631929931640625 : Int) * 68955530222301018025830337461671291331004597786689740420272872903815207770147700745740928159286044858653127189671873980589745568497586709914358787889 * (79070988086365772578816 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogP6) / ((1 : Rat) - (q11EdgeS002G035082F00LogY ^ 2))) = N3.frac (29635209711803890939361815838566763107586092141700470679827115679402855349347036140539563514841958914244606301818631929931640625) (68919936362353856986128338547812409081781327292925251697547839189702859770755406700661118488451542672387777421603684414420530857757263228840248868864) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (68919936362353856986128338547812409081781327292925251697547839189702859770755406700661118488451542672387777421603684414420530857757263228840248868864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (34459968181176928493064169273906204540890663646462625848773919594851429885377703350330559244225771336193888710801842207210265428878631614420124434432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (29635209711803890939361815838566763107586092141700470679827115679402855349347036140539563514841958914244606301818631929931640625 : Int) * (34459968181176928493064169273906204540890663646462625848773919594851429885377703350330559244225771336193888710801842207210265428878631614420124434432 : Int) = (29635209711803890939361815838566763107586092141700470679827115679402855349347036140539563514841958914244606301818631929931640625 : Int) * 1 * 68919936362353856986128338547812409081781327292925251697547839189702859770755406700661118488451542672387777421603684414420530857757263228840248868864 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogP6) / ((1 : Rat) - (q11EdgeS002G035082F00LogY ^ 2)))) = N3.frac (29635209711803890939361815838566763107586092141700470679827115679402855349347036140539563514841958914244606301818631929931640625) (34459968181176928493064169273906204540890663646462625848773919594851429885377703350330559244225771336193888710801842207210265428878631614420124434432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G035082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G035082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G035082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G035082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1150634315657 : Int) * 137438953472 - (143829289457 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS002G035082F00LogUp - q11EdgeS002G035082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1150634315656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (143829289457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1150634315656 : Int) = (1 : Int) * 1099511627776 * (143829289457 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G035082F00LogUp - q11EdgeS002G035082F00LogDown) / q11EdgeS002G035082F00LogDown) = N3.frac (1) (1150634315656) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6101347235088670337252425206566243889705999626713760397504091571974544423060509704706034548101765298064901559431242706261954103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (34459968181176928493064169273906204540890663646462625848773919594851429885377703350330559244225771336193888710801842207210265428878631614420124434432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4922852597310989784723452753415172077270094806637517978396274227835918555053957621475794177746538762313412672971691743887180775554090230631446347776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((277289530455365580116781466168923397497434754687612622845320302990778600780219795946199974872601956394709316300625142515296040 : Int) * 34459968181176928493064169273906204540890663646462625848773919594851429885377703350330559244225771336193888710801842207210265428878631614420124434432 - (29635209711803890939361815838566763107586092141700470679827115679402855349347036140539563514841958914244606301818631929931640625 : Int) * 6101347235088670337252425206566243889705999626713760397504091571974544423060509704706034548101765298064901559431242706261954103) * (4922852597310989784723452753415172077270094806637517978396274227835918555053957621475794177746538762313412672971691743887180775554090230631446347776 : Int) = (223730175092960927004152547991496515970752661762322577757613471655127803299401936086599780404496785954526367266189065530424292314982305574055405305 : Int) * 6101347235088670337252425206566243889705999626713760397504091571974544423060509704706034548101765298064901559431242706261954103 * 34459968181176928493064169273906204540890663646462625848773919594851429885377703350330559244225771336193888710801842207210265428878631614420124434432 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogP6) / ((1 : Rat) - (q11EdgeS002G035082F00LogY ^ 2))))) = N3.frac (223730175092960927004152547991496515970752661762322577757613471655127803299401936086599780404496785954526367266189065530424292314982305574055405305) (4922852597310989784723452753415172077270094806637517978396274227835918555053957621475794177746538762313412672971691743887180775554090230631446347776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G035082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4922852597310989784723452753415172077270094806637517978396274227835918555053957621475794177746538762313412672971691743887180775554090230631446347776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2347399042754645244943357826907716787943885234183081616590630639951667096640566645372292603371877080113130890355916854804602039124531855884288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((223730175092960927004152547991496515970752661762322577757613471655127803299401936086599780404496785954526367266189065530424292314982305574055405305 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 4922852597310989784723452753415172077270094806637517978396274227835918555053957621475794177746538762313412672971691743887180775554090230631446347776) * (2347399042754645244943357826907716787943885234183081616590630639951667096640566645372292603371877080113130890355916854804602039124531855884288000000000000000000000 : Int) = (4987961945299105666313414786918107087639424800505900760689906144891055790220297271934157298356914465251684860133678605810879692902626667585188208858627016318798413 : Int) * 4922852597310989784723452753415172077270094806637517978396274227835918555053957621475794177746538762313412672971691743887180775554090230631446347776 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogP6) / ((1 : Rat) - (q11EdgeS002G035082F00LogY ^ 2))))) + ((q11EdgeS002G035082F00LogK : Rat) * L2.lo)) = N3.frac (4987961945299105666313414786918107087639424800505900760689906144891055790220297271934157298356914465251684860133678605810879692902626667585188208858627016318798413) (2347399042754645244943357826907716787943885234183081616590630639951667096640566645372292603371877080113130890355916854804602039124531855884288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6101347235088670337252425206566243889705999626713760397504091571974544423060509704706034548101765298064901559431242706261954103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34459968181176928493064169273906204540890663646462625848773919594851429885377703350330559244225771336193888710801842207210265428878631614420124434432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (34459968181176928493064169273906204540890663646462625848773919594851429885377703350330559244225771336193888710801842207210265428878631614420124434432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((277289530455365580116781466168923397497434754687612622845320302990778600780219795946199974872601956394709316300625142515296040 : Int) * 34459968181176928493064169273906204540890663646462625848773919594851429885377703350330559244225771336193888710801842207210265428878631614420124434432 + (29635209711803890939361815838566763107586092141700470679827115679402855349347036140539563514841958914244606301818631929931640625 : Int) * 6101347235088670337252425206566243889705999626713760397504091571974544423060509704706034548101765298064901559431242706261954103) * (34459968181176928493064169273906204540890663646462625848773919594851429885377703350330559244225771336193888710801842207210265428878631614420124434432 : Int) = (1566111225650726489088338255364083393673992264013391570518466485869295564455467783965004173530171573962763697893007376541459258808513402878251118385 : Int) * 6101347235088670337252425206566243889705999626713760397504091571974544423060509704706034548101765298064901559431242706261954103 * 34459968181176928493064169273906204540890663646462625848773919594851429885377703350330559244225771336193888710801842207210265428878631614420124434432 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogP6) / ((1 : Rat) - (q11EdgeS002G035082F00LogY ^ 2))))) = N3.frac (1566111225650726489088338255364083393673992264013391570518466485869295564455467783965004173530171573962763697893007376541459258808513402878251118385) (34459968181176928493064169273906204540890663646462625848773919594851429885377703350330559244225771336193888710801842207210265428878631614420124434432) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (34459968181176928493064169273906204540890663646462625848773919594851429885377703350330559244225771336193888710801842207210265428878631614420124434432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1150634315656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (34459968181176928493064169273906204540890663646462625848773919594851429885377703350330559244225771336193888710801842207210265428878631614420124434432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1566111225650726489088338255364083393673992264013391570518466485869295564455467783965004173530171573962763697893007376541459258808513402878251118385 : Int) * 1150634315656 + (1 : Int) * 34459968181176928493064169273906204540890663646462625848773919594851429885377703350330559244225771336193888710801842207210265428878631614420124434432) * (34459968181176928493064169273906204540890663646462625848773919594851429885377703350330559244225771336193888710801842207210265428878631614420124434432 : Int) = (1566111225680675159758333527088225629969864334829216827034722267424107031115833382183911690571089329023270235990214741436563930561694691199894564657 : Int) * 34459968181176928493064169273906204540890663646462625848773919594851429885377703350330559244225771336193888710801842207210265428878631614420124434432 * 1150634315656 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogP6) / ((1 : Rat) - (q11EdgeS002G035082F00LogY ^ 2))))) + ((q11EdgeS002G035082F00LogUp - q11EdgeS002G035082F00LogDown) / q11EdgeS002G035082F00LogDown)) = N3.frac (1566111225680675159758333527088225629969864334829216827034722267424107031115833382183911690571089329023270235990214741436563930561694691199894564657) (34459968181176928493064169273906204540890663646462625848773919594851429885377703350330559244225771336193888710801842207210265428878631614420124434432) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G035082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (34459968181176928493064169273906204540890663646462625848773919594851429885377703350330559244225771336193888710801842207210265428878631614420124434432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (16431793299282516714603504788354017515607196639281571316134414479661669676483966517606048223603139560791916232491417983632214273871722991190016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1566111225680675159758333527088225629969864334829216827034722267424107031115833382183911690571089329023270235990214741436563930561694691199894564657 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 34459968181176928493064169273906204540890663646462625848773919594851429885377703350330559244225771336193888710801842207210265428878631614420124434432) * (16431793299282516714603504788354017515607196639281571316134414479661669676483966517606048223603139560791916232491417983632214273871722991190016000000000000000000000 : Int) = (34915733617108020303285703051660278133894993402923838110413840445409570843491973704996633741065189423471969221807965796216326398181976951151097241353343699709065189 : Int) * 34459968181176928493064169273906204540890663646462625848773919594851429885377703350330559244225771336193888710801842207210265428878631614420124434432 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogP6) / ((1 : Rat) - (q11EdgeS002G035082F00LogY ^ 2))))) + ((q11EdgeS002G035082F00LogUp - q11EdgeS002G035082F00LogDown) / q11EdgeS002G035082F00LogDown)) + ((q11EdgeS002G035082F00LogK : Rat) * L2.hi)) = N3.frac (34915733617108020303285703051660278133894993402923838110413840445409570843491973704996633741065189423471969221807965796216326398181976951151097241353343699709065189) (16431793299282516714603504788354017515607196639281571316134414479661669676483966517606048223603139560791916232491417983632214273871722991190016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2347399042754645244943357826907716787943885234183081616590630639951667096640566645372292603371877080113130890355916854804602039124531855884288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2336339948117 : Int) * 2347399042754645244943357826907716787943885234183081616590630639951667096640566645372292603371877080113130890355916854804602039124531855884288000000000000000000000 ≤ (4987961945299105666313414786918107087639424800505900760689906144891055790220297271934157298356914465251684860133678605810879692902626667585188208858627016318798413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1279806033582399428055207447359932617883714694744862368841246135471533852354571900047357305266933227583052615796833292828881264005595593985157773132158426035519488 rfl
  have hInt114 : (4987961945299105666313414786918107087639424800505900760689906144891055790220297271934157298356914465251684860133678605810879692902626667585188208858627016318798413 : Int) * 1099511627776 < ((2336339948117 : Int)+1) * 2347399042754645244943357826907716787943885234183081616590630639951667096640566645372292603371877080113130890355916854804602039124531855884288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067593009172245816888150379547784170060170539438219247749384504480133244285994745324935298104943852530078274559083561975720775118936261899130226867841573964480511 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogP6) / ((1 : Rat) - (q11EdgeS002G035082F00LogY ^ 2))))) + ((q11EdgeS002G035082F00LogK : Rat) * L2.lo))) = N3.frac (2336339948117) 1099511627776 := root129_rdn_cert (2336339948117 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (16431793299282516714603504788354017515607196639281571316134414479661669676483966517606048223603139560791916232491417983632214273871722991190016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2336339948119 : Int)-1) * 16431793299282516714603504788354017515607196639281571316134414479661669676483966517606048223603139560791916232491417983632214273871722991190016000000000000000000000 < (34915733617108020303285703051660278133894993402923838110413840445409570843491973704996633741065189423471969221807965796216326398181976951151097241353343699709065189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8228577669300373355573177329202824019040389003630823404768806987645165969274548943105774648944982965446952521605270081064268401706812249288184447508403580687089663 rfl
  have hInt118 : (34915733617108020303285703051660278133894993402923838110413840445409570843491973704996633741065189423471969221807965796216326398181976951151097241353343699709065189 : Int) * 1099511627776 ≤ (2336339948119 : Int) * 16431793299282516714603504788354017515607196639281571316134414479661669676483966517606048223603139560791916232491417983632214273871722991190016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8203215629982143359030327459151193496566807635650747911365607492016503707209417574500273574658156595344963710886147902567945872164910741901831552491596419312910336 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogP6) / ((1 : Rat) - (q11EdgeS002G035082F00LogY ^ 2))))) + ((q11EdgeS002G035082F00LogUp - q11EdgeS002G035082F00LogDown) / q11EdgeS002G035082F00LogDown)) + ((q11EdgeS002G035082F00LogK : Rat) * L2.hi))) = N3.frac (2336339948119) 1099511627776 := root129_rup_cert (2336339948119 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G035082F00LogPositive.lo = N3.frac (2336339948117) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G035082F00LogPositive.hi = N3.frac (2336339948119) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2336339948117 : Int) * 1099511627776 = (2336339948117 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogP6) / ((1 : Rat) - (q11EdgeS002G035082F00LogY ^ 2))))) + ((q11EdgeS002G035082F00LogK : Rat) * L2.lo))) = q11EdgeS002G035082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2336339948119 : Int) * 1099511627776 = (2336339948119 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082F00LogY * q11EdgeS002G035082F00LogP6) / ((1 : Rat) - (q11EdgeS002G035082F00LogY ^ 2))))) + ((q11EdgeS002G035082F00LogUp - q11EdgeS002G035082F00LogDown) / q11EdgeS002G035082F00LogDown)) + ((q11EdgeS002G035082F00LogK : Rat) * L2.hi))) = q11EdgeS002G035082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G035082F00LogValue : QI := ⟨((2336339948117 : Rat) / 1099511627776), ((2336339948119 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G035082F00LogValue_exact : logI q11EdgeS002G035082F00LogArgument = q11EdgeS002G035082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G035082F00LogArgument q11EdgeS002G035082F00LogK q11EdgeS002G035082F00LogPositive q11EdgeS002G035082F00LogValue q11EdgeS002G035082F00LogK_exact q11EdgeS002G035082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F00LogArgument = N3.frac (212614497029655170824470019708775775452660601) (25396004244882213731232465343880040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25396004244882213731232465343880040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25396004244882213731232465343880040024999999 rfl
  have hInt7 : (0 : Int) * 25396004244882213731232465343880040025000000 < (212614497029655170824470019708775775452660601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212614497029655170824470019708775775452660600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G035082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082F00LogPositive.lo = N3.frac (2336339948117) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G035082F00LogPositive.hi = N3.frac (2336339948119) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G035082F00LogValue.lo = N3.frac (2336339948117) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G035082F00LogValue.hi = N3.frac (2336339948119) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2336339948117 : Int) * 1099511627776 = (2336339948117 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G035082F00LogPositive.lo = q11EdgeS002G035082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2336339948119 : Int) * 1099511627776 = (2336339948119 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G035082F00LogPositive.hi = q11EdgeS002G035082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G035082F00AtanMagnitude : Rat := ((692657038251363251681 : Rat) / 48427969650000000000)
def q11EdgeS002G035082F00AtanReduced : Rat := ((48427969650000000000 : Rat) / 692657038251363251681)
def q11EdgeS002G035082F00AtanRatio : Rat := ((48427969650000000000 : Rat) / 692657038251363251681)
def q11EdgeS002G035082F00AtanDown : Rat := ((9609213651 : Rat) / 137438953472)
def q11EdgeS002G035082F00AtanUp : Rat := ((76873709209 : Rat) / 1099511627776)
def q11EdgeS002G035082F00AtanIndex : Nat := 0
theorem q11EdgeS002G035082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G035082F00AtanArgument = q11EdgeS002G035082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G035082F00AtanArgument = N3.frac (692657038251363251681) (48427969650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48427969650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48427969649999999999 rfl
  have hInt5 : (0 : Int) * 48427969650000000000 ≤ (692657038251363251681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 692657038251363251681 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G035082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G035082F00AtanMagnitude = N3.frac (692657038251363251681) (48427969650000000000) := rfl
  have hInt8 : (48427969650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48427969650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (692657038251363251681 : Int) * 48427969650000000000 = (692657038251363251681 : Int) * 48427969650000000000 := rfl
  have hBridge11 : q11EdgeS002G035082F00AtanArgument = q11EdgeS002G035082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G035082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G035082F00AtanMagnitude = q11EdgeS002G035082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G035082F00AtanMagnitude = N3.frac (692657038251363251681) (48427969650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48427969650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48427969649999999999 rfl
  have hInt5 : (1 : Int) * 48427969650000000000 < (692657038251363251681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644229068601363251680 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G035082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (48427969650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (692657038251363251681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (692657038251363251681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 48427969650000000000 * (692657038251363251681 : Int) = (48427969650000000000 : Int) * 1 * (692657038251363251681 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G035082F00AtanMagnitude) = N3.frac (48427969650000000000) (692657038251363251681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G035082F00AtanReduced = N3.frac (48427969650000000000) (692657038251363251681) := rfl
  have hInt14 : (692657038251363251681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (692657038251363251681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (48427969650000000000 : Int) * 692657038251363251681 = (48427969650000000000 : Int) * 692657038251363251681 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G035082F00AtanMagnitude) = q11EdgeS002G035082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G035082F00AtanIndex_exact : atIdx q11EdgeS002G035082F00AtanReduced = q11EdgeS002G035082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G035082F00AtanReduced = N3.frac (48427969650000000000) (692657038251363251681) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (692657038251363251681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 692657038251363251680 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (48427969650000000000 : Int) * 8 < (1 : Int) * 692657038251363251681 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305233281051363251680 rfl
  have hBridge13 : q11EdgeS002G035082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G035082F00AtanIndex]
theorem q11EdgeS002G035082F00AtanRatio_exact : (q11EdgeS002G035082F00AtanReduced - (q11EdgeS002G035082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G035082F00AtanReduced * ((q11EdgeS002G035082F00AtanIndex : Rat) / 4)) = q11EdgeS002G035082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G035082F00AtanReduced = N3.frac (48427969650000000000) (692657038251363251681) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G035082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G035082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G035082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G035082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (692657038251363251681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (692657038251363251681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((48427969650000000000 : Int) * 1 - (0 : Int) * 692657038251363251681) * (692657038251363251681 : Int) = (48427969650000000000 : Int) * 692657038251363251681 * 1 := rfl
  have hBridge16 : (q11EdgeS002G035082F00AtanReduced - ((q11EdgeS002G035082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (48427969650000000000) (692657038251363251681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (692657038251363251681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48427969650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 692657038251363251681 * 1 := rfl
  have hBridge22 : (q11EdgeS002G035082F00AtanReduced * ((q11EdgeS002G035082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G035082F00AtanReduced * ((q11EdgeS002G035082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (692657038251363251681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (692657038251363251681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (48427969650000000000 : Int) * 1 * (692657038251363251681 : Int) = (48427969650000000000 : Int) * 692657038251363251681 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082F00AtanReduced - ((q11EdgeS002G035082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082F00AtanReduced * ((q11EdgeS002G035082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (48427969650000000000) (692657038251363251681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G035082F00AtanRatio = N3.frac (48427969650000000000) (692657038251363251681) := rfl
  have hInt35 : (692657038251363251681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (692657038251363251681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (48427969650000000000 : Int) * 692657038251363251681 = (48427969650000000000 : Int) * 692657038251363251681 := rfl
  have hBridge38 : ((q11EdgeS002G035082F00AtanReduced - ((q11EdgeS002G035082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082F00AtanReduced * ((q11EdgeS002G035082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G035082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G035082F00AtanDown_exact : rdn q11EdgeS002G035082F00AtanRatio = q11EdgeS002G035082F00AtanDown := by
  have hBridge1 : q11EdgeS002G035082F00AtanRatio = N3.frac (48427969650000000000) (692657038251363251681) := rfl
  have hInt2 : 0 < (692657038251363251681 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (76873709208 : Int) * 692657038251363251681 ≤ (48427969650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 348393579097488821352 rfl
  have hInt4 : (48427969650000000000 : Int) * 1099511627776 < ((76873709208 : Int)+1) * 692657038251363251681 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344263459153874430328 rfl
  have hBridge5 : (rdn q11EdgeS002G035082F00AtanRatio) = N3.frac (76873709208) 1099511627776 := root129_rdn_cert (76873709208 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082F00AtanDown = N3.frac (9609213651) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76873709208 : Int) * 137438953472 = (9609213651 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G035082F00AtanRatio) = q11EdgeS002G035082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G035082F00AtanUp_exact : rup q11EdgeS002G035082F00AtanRatio = q11EdgeS002G035082F00AtanUp := by
  have hBridge1 : q11EdgeS002G035082F00AtanRatio = N3.frac (48427969650000000000) (692657038251363251681) := rfl
  have hInt2 : 0 < (692657038251363251681 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((76873709209 : Int)-1) * 692657038251363251681 < (48427969650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348393579097488821351 rfl
  have hInt4 : (48427969650000000000 : Int) * 1099511627776 ≤ (76873709209 : Int) * 692657038251363251681 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344263459153874430329 rfl
  have hBridge5 : (rup q11EdgeS002G035082F00AtanRatio) = N3.frac (76873709209) 1099511627776 := root129_rup_cert (76873709209 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082F00AtanUp = N3.frac (76873709209) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76873709209 : Int) * 1099511627776 = (76873709209 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G035082F00AtanRatio) = q11EdgeS002G035082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G035082F00AtanH0 : Rat := ((924385168582148577369778287935935890586981468230097708074865294675107614479593194150542029271266458763442631307973 : Rat) / (385 * 2 ^ 370))
def q11EdgeS002G035082F00AtanH1 : Rat := ((48872915382038958718630497150104415255241663575862084392882969081673832101340816690794341001 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS002G035082F00AtanH2 : Rat := ((517173753728292807490475376379280076632260964764027747631219745480053 : Rat) / (385 * 2 ^ 222))
def q11EdgeS002G035082F00AtanH3 : Rat := ((3910068268832447216244317591435910299282647671 : Rat) / (77 * 2 ^ 148))
def q11EdgeS002G035082F00AtanH4 : Rat := ((206953092363349306654415 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G035082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082F00AtanP1 : Rat := ((92336986990564749801 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G035082F00AtanP2 : Rat := ((8526119166495723850155403120317729539601 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G035082F00AtanP3 : Rat := ((787276154556720421145012913310709814895750443605251486369401 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G035082F00AtanP4 : Rat := ((72694708041285736795952331380807292240628870536595957091341269970575063427239201 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G035082F00AtanP5 : Rat := ((6712410310691103783300483927009424136072872941668299207580174416907806835538380457281090706744149001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G035082F00AtanP6 : Rat := ((619803743533617140334549712663062601480935129312720524741063331101436356996034480875351063452756176541655204496229098801 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G035082F00AtanH6_exact : hsum (-q11EdgeS002G035082F00AtanDown ^ 2) 6 0 = q11EdgeS002G035082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G035082F00AtanDown = N3.frac (9609213651) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9609213651 : Int) * (9609213651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92336986990564749801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F00AtanDown ^ 2) = (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) := pow_two q11EdgeS002G035082F00AtanDown
  have hBridge8 : (q11EdgeS002G035082F00AtanDown ^ 2) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F00AtanDown ^ 2)) = N3.frac (-92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G035082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G035082F00AtanH5_exact : hsum (-q11EdgeS002G035082F00AtanDown ^ 2) 5 1 = q11EdgeS002G035082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G035082F00AtanDown = N3.frac (9609213651) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9609213651 : Int) * (9609213651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92336986990564749801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F00AtanDown ^ 2) = (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) := pow_two q11EdgeS002G035082F00AtanDown
  have hBridge8 : (q11EdgeS002G035082F00AtanDown ^ 2) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F00AtanDown ^ 2)) = N3.frac (-92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-92336986990564749801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F00AtanDown ^ 2)) * q11EdgeS002G035082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082F00AtanDown ^ 2)) * q11EdgeS002G035082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082F00AtanDown ^ 2)) * q11EdgeS002G035082F00AtanH6)) = q11EdgeS002G035082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F00AtanDown ^ 2) 5 0 q11EdgeS002G035082F00AtanH6 q11EdgeS002G035082F00AtanH5 q11EdgeS002G035082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7f08570370881a63 : q11EdgeS002G035082F00AtanH4 = N3.frac (206953092363349306654415) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G035082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F00AtanH4_exact : hsum (-q11EdgeS002G035082F00AtanDown ^ 2) 4 2 = q11EdgeS002G035082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G035082F00AtanDown = N3.frac (9609213651) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9609213651 : Int) * (9609213651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92336986990564749801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F00AtanDown ^ 2) = (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) := pow_two q11EdgeS002G035082F00AtanDown
  have hBridge8 : (q11EdgeS002G035082F00AtanDown ^ 2) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F00AtanDown ^ 2)) = N3.frac (-92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F00AtanH4 = N3.frac (206953092363349306654415) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7f08570370881a63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-92336986990564749801 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-92336986990564749801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F00AtanDown ^ 2)) * q11EdgeS002G035082F00AtanH5) = N3.frac (-92336986990564749801) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-92336986990564749801 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206953092363349306654415 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082F00AtanDown ^ 2)) * q11EdgeS002G035082F00AtanH5)) = N3.frac (206953092363349306654415) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206953092363349306654415 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206953092363349306654415 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082F00AtanDown ^ 2)) * q11EdgeS002G035082F00AtanH5)) = q11EdgeS002G035082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F00AtanDown ^ 2) 4 1 q11EdgeS002G035082F00AtanH5 q11EdgeS002G035082F00AtanH4 q11EdgeS002G035082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_240ec0adc7548ff5 : q11EdgeS002G035082F00AtanH3 = N3.frac (3910068268832447216244317591435910299282647671) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G035082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F00AtanH3_exact : hsum (-q11EdgeS002G035082F00AtanDown ^ 2) 3 3 = q11EdgeS002G035082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G035082F00AtanDown = N3.frac (9609213651) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9609213651 : Int) * (9609213651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92336986990564749801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F00AtanDown ^ 2) = (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) := pow_two q11EdgeS002G035082F00AtanDown
  have hBridge8 : (q11EdgeS002G035082F00AtanDown ^ 2) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F00AtanDown ^ 2)) = N3.frac (-92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F00AtanH3 = N3.frac (3910068268832447216244317591435910299282647671) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_240ec0adc7548ff5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F00AtanH4 = N3.frac (206953092363349306654415) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7f08570370881a63
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-92336986990564749801 : Int) * (206953092363349306654415 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-2123269444134636666566974935743046538557935 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F00AtanDown ^ 2)) * q11EdgeS002G035082F00AtanH4) = N3.frac (-2123269444134636666566974935743046538557935) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-2123269444134636666566974935743046538557935 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3910068268832447216244317591435910299282647671 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082F00AtanDown ^ 2)) * q11EdgeS002G035082F00AtanH4)) = N3.frac (3910068268832447216244317591435910299282647671) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3910068268832447216244317591435910299282647671 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3910068268832447216244317591435910299282647671 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082F00AtanDown ^ 2)) * q11EdgeS002G035082F00AtanH4)) = q11EdgeS002G035082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F00AtanDown ^ 2) 3 2 q11EdgeS002G035082F00AtanH4 q11EdgeS002G035082F00AtanH3 q11EdgeS002G035082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fd26fd250d998cfd : q11EdgeS002G035082F00AtanH2 = N3.frac (517173753728292807490475376379280076632260964764027747631219745480053) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G035082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F00AtanH2_exact : hsum (-q11EdgeS002G035082F00AtanDown ^ 2) 2 4 = q11EdgeS002G035082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G035082F00AtanDown = N3.frac (9609213651) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9609213651 : Int) * (9609213651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92336986990564749801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F00AtanDown ^ 2) = (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) := pow_two q11EdgeS002G035082F00AtanDown
  have hBridge8 : (q11EdgeS002G035082F00AtanDown ^ 2) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F00AtanDown ^ 2)) = N3.frac (-92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F00AtanH2 = N3.frac (517173753728292807490475376379280076632260964764027747631219745480053) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_fd26fd250d998cfd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F00AtanH3 = N3.frac (3910068268832447216244317591435910299282647671) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_240ec0adc7548ff5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-92336986990564749801 : Int) * (3910068268832447216244317591435910299282647671 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-361043922871401711372932809169562767050813073975654526004950363471 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F00AtanDown ^ 2)) * q11EdgeS002G035082F00AtanH3) = N3.frac (-361043922871401711372932809169562767050813073975654526004950363471) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-361043922871401711372932809169562767050813073975654526004950363471 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (517173753728292807490475376379280076632260964764027747631219745480053 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082F00AtanDown ^ 2)) * q11EdgeS002G035082F00AtanH3)) = N3.frac (517173753728292807490475376379280076632260964764027747631219745480053) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (517173753728292807490475376379280076632260964764027747631219745480053 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (517173753728292807490475376379280076632260964764027747631219745480053 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082F00AtanDown ^ 2)) * q11EdgeS002G035082F00AtanH3)) = q11EdgeS002G035082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F00AtanDown ^ 2) 2 3 q11EdgeS002G035082F00AtanH3 q11EdgeS002G035082F00AtanH2 q11EdgeS002G035082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_64094e2a9463810b : q11EdgeS002G035082F00AtanH1 = N3.frac (48872915382038958718630497150104415255241663575862084392882969081673832101340816690794341001) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G035082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F00AtanH1_exact : hsum (-q11EdgeS002G035082F00AtanDown ^ 2) 1 5 = q11EdgeS002G035082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G035082F00AtanDown = N3.frac (9609213651) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9609213651 : Int) * (9609213651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92336986990564749801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F00AtanDown ^ 2) = (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) := pow_two q11EdgeS002G035082F00AtanDown
  have hBridge8 : (q11EdgeS002G035082F00AtanDown ^ 2) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F00AtanDown ^ 2)) = N3.frac (-92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F00AtanH1 = N3.frac (48872915382038958718630497150104415255241663575862084392882969081673832101340816690794341001) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_64094e2a9463810b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F00AtanH2 = N3.frac (517173753728292807490475376379280076632260964764027747631219745480053) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_fd26fd250d998cfd
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-92336986990564749801 : Int) * (517173753728292807490475376379280076632260964764027747631219745480053 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-47754266169870910734659075748748915019764882241502212683053493638655974738157600581219453 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F00AtanDown ^ 2)) * q11EdgeS002G035082F00AtanH2) = N3.frac (-47754266169870910734659075748748915019764882241502212683053493638655974738157600581219453) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-47754266169870910734659075748748915019764882241502212683053493638655974738157600581219453 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48872915382038958718630497150104415255241663575862084392882969081673832101340816690794341001 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082F00AtanDown ^ 2)) * q11EdgeS002G035082F00AtanH2)) = N3.frac (48872915382038958718630497150104415255241663575862084392882969081673832101340816690794341001) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48872915382038958718630497150104415255241663575862084392882969081673832101340816690794341001 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48872915382038958718630497150104415255241663575862084392882969081673832101340816690794341001 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082F00AtanDown ^ 2)) * q11EdgeS002G035082F00AtanH2)) = q11EdgeS002G035082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F00AtanDown ^ 2) 1 4 q11EdgeS002G035082F00AtanH2 q11EdgeS002G035082F00AtanH1 q11EdgeS002G035082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_08dd591ddea1b5c4 : q11EdgeS002G035082F00AtanH0 = N3.frac (924385168582148577369778287935935890586981468230097708074865294675107614479593194150542029271266458763442631307973) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G035082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F00AtanH0_exact : hsum (-q11EdgeS002G035082F00AtanDown ^ 2) 0 6 = q11EdgeS002G035082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G035082F00AtanDown = N3.frac (9609213651) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9609213651 : Int) * (9609213651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92336986990564749801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F00AtanDown ^ 2) = (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) := pow_two q11EdgeS002G035082F00AtanDown
  have hBridge8 : (q11EdgeS002G035082F00AtanDown ^ 2) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F00AtanDown ^ 2)) = N3.frac (-92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F00AtanH0 = N3.frac (924385168582148577369778287935935890586981468230097708074865294675107614479593194150542029271266458763442631307973) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_08dd591ddea1b5c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F00AtanH1 = N3.frac (48872915382038958718630497150104415255241663575862084392882969081673832101340816690794341001) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_64094e2a9463810b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-92336986990564749801 : Int) * (48872915382038958718630497150104415255241663575862084392882969081673832101340816690794341001 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-1504259250607434393370542542292339085607619851518317752777097941750471581590038600586663851944754719867413630267 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F00AtanDown ^ 2)) * q11EdgeS002G035082F00AtanH1) = N3.frac (-1504259250607434393370542542292339085607619851518317752777097941750471581590038600586663851944754719867413630267) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-1504259250607434393370542542292339085607619851518317752777097941750471581590038600586663851944754719867413630267 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (924385168582148577369778287935935890586981468230097708074865294675107614479593194150542029271266458763442631307973 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082F00AtanDown ^ 2)) * q11EdgeS002G035082F00AtanH1)) = N3.frac (924385168582148577369778287935935890586981468230097708074865294675107614479593194150542029271266458763442631307973) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (924385168582148577369778287935935890586981468230097708074865294675107614479593194150542029271266458763442631307973 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (924385168582148577369778287935935890586981468230097708074865294675107614479593194150542029271266458763442631307973 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082F00AtanDown ^ 2)) * q11EdgeS002G035082F00AtanH1)) = q11EdgeS002G035082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F00AtanDown ^ 2) 0 5 q11EdgeS002G035082F00AtanH1 q11EdgeS002G035082F00AtanH0 q11EdgeS002G035082F00AtanH1_exact hBridge33
theorem q11EdgeS002G035082F00AtanP0_exact : (q11EdgeS002G035082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G035082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G035082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d2579e904bf70a0d : q11EdgeS002G035082F00AtanP1 = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G035082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F00AtanP1_exact : (q11EdgeS002G035082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G035082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G035082F00AtanP1 = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d2579e904bf70a0d
  have hBridge2 : q11EdgeS002G035082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082F00AtanDown = N3.frac (9609213651) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9609213651 : Int) * (9609213651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92336986990564749801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F00AtanDown ^ 2) = (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) := pow_two q11EdgeS002G035082F00AtanDown
  have hBridge10 : (q11EdgeS002G035082F00AtanDown ^ 2) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (92336986990564749801 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92336986990564749801 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F00AtanP0 * (q11EdgeS002G035082F00AtanDown ^ 2)) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92336986990564749801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (92336986990564749801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F00AtanP0 * (q11EdgeS002G035082F00AtanDown ^ 2)) = q11EdgeS002G035082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F00AtanDown ^ 2) 0 q11EdgeS002G035082F00AtanP0 q11EdgeS002G035082F00AtanP1 q11EdgeS002G035082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0f3904225d0b423f : q11EdgeS002G035082F00AtanP2 = N3.frac (8526119166495723850155403120317729539601) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G035082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F00AtanP2_exact : (q11EdgeS002G035082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G035082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G035082F00AtanP2 = N3.frac (8526119166495723850155403120317729539601) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0f3904225d0b423f
  have hBridge2 : q11EdgeS002G035082F00AtanP1 = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d2579e904bf70a0d
  have hBridge3 : q11EdgeS002G035082F00AtanDown = N3.frac (9609213651) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9609213651 : Int) * (9609213651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92336986990564749801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F00AtanDown ^ 2) = (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) := pow_two q11EdgeS002G035082F00AtanDown
  have hBridge10 : (q11EdgeS002G035082F00AtanDown ^ 2) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92336986990564749801 : Int) * (92336986990564749801 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (8526119166495723850155403120317729539601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F00AtanP1 * (q11EdgeS002G035082F00AtanDown ^ 2)) = N3.frac (8526119166495723850155403120317729539601) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8526119166495723850155403120317729539601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (8526119166495723850155403120317729539601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F00AtanP1 * (q11EdgeS002G035082F00AtanDown ^ 2)) = q11EdgeS002G035082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F00AtanDown ^ 2) 1 q11EdgeS002G035082F00AtanP1 q11EdgeS002G035082F00AtanP2 q11EdgeS002G035082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a3220dc1d92e9c07 : q11EdgeS002G035082F00AtanP3 = N3.frac (787276154556720421145012913310709814895750443605251486369401) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G035082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F00AtanP3_exact : (q11EdgeS002G035082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G035082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G035082F00AtanP3 = N3.frac (787276154556720421145012913310709814895750443605251486369401) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a3220dc1d92e9c07
  have hBridge2 : q11EdgeS002G035082F00AtanP2 = N3.frac (8526119166495723850155403120317729539601) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0f3904225d0b423f
  have hBridge3 : q11EdgeS002G035082F00AtanDown = N3.frac (9609213651) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9609213651 : Int) * (9609213651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92336986990564749801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F00AtanDown ^ 2) = (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) := pow_two q11EdgeS002G035082F00AtanDown
  have hBridge10 : (q11EdgeS002G035082F00AtanDown ^ 2) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8526119166495723850155403120317729539601 : Int) * (92336986990564749801 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (787276154556720421145012913310709814895750443605251486369401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F00AtanP2 * (q11EdgeS002G035082F00AtanDown ^ 2)) = N3.frac (787276154556720421145012913310709814895750443605251486369401) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (787276154556720421145012913310709814895750443605251486369401 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (787276154556720421145012913310709814895750443605251486369401 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F00AtanP2 * (q11EdgeS002G035082F00AtanDown ^ 2)) = q11EdgeS002G035082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F00AtanDown ^ 2) 2 q11EdgeS002G035082F00AtanP2 q11EdgeS002G035082F00AtanP3 q11EdgeS002G035082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_06db068bce44f711 : q11EdgeS002G035082F00AtanP4 = N3.frac (72694708041285736795952331380807292240628870536595957091341269970575063427239201) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G035082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F00AtanP4_exact : (q11EdgeS002G035082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G035082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G035082F00AtanP4 = N3.frac (72694708041285736795952331380807292240628870536595957091341269970575063427239201) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_06db068bce44f711
  have hBridge2 : q11EdgeS002G035082F00AtanP3 = N3.frac (787276154556720421145012913310709814895750443605251486369401) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a3220dc1d92e9c07
  have hBridge3 : q11EdgeS002G035082F00AtanDown = N3.frac (9609213651) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9609213651 : Int) * (9609213651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92336986990564749801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F00AtanDown ^ 2) = (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) := pow_two q11EdgeS002G035082F00AtanDown
  have hBridge10 : (q11EdgeS002G035082F00AtanDown ^ 2) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (787276154556720421145012913310709814895750443605251486369401 : Int) * (92336986990564749801 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (72694708041285736795952331380807292240628870536595957091341269970575063427239201 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F00AtanP3 * (q11EdgeS002G035082F00AtanDown ^ 2)) = N3.frac (72694708041285736795952331380807292240628870536595957091341269970575063427239201) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72694708041285736795952331380807292240628870536595957091341269970575063427239201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (72694708041285736795952331380807292240628870536595957091341269970575063427239201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F00AtanP3 * (q11EdgeS002G035082F00AtanDown ^ 2)) = q11EdgeS002G035082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F00AtanDown ^ 2) 3 q11EdgeS002G035082F00AtanP3 q11EdgeS002G035082F00AtanP4 q11EdgeS002G035082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_47fd209193c1c59a : q11EdgeS002G035082F00AtanP5 = N3.frac (6712410310691103783300483927009424136072872941668299207580174416907806835538380457281090706744149001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G035082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F00AtanP5_exact : (q11EdgeS002G035082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G035082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G035082F00AtanP5 = N3.frac (6712410310691103783300483927009424136072872941668299207580174416907806835538380457281090706744149001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_47fd209193c1c59a
  have hBridge2 : q11EdgeS002G035082F00AtanP4 = N3.frac (72694708041285736795952331380807292240628870536595957091341269970575063427239201) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_06db068bce44f711
  have hBridge3 : q11EdgeS002G035082F00AtanDown = N3.frac (9609213651) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9609213651 : Int) * (9609213651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92336986990564749801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F00AtanDown ^ 2) = (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) := pow_two q11EdgeS002G035082F00AtanDown
  have hBridge10 : (q11EdgeS002G035082F00AtanDown ^ 2) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72694708041285736795952331380807292240628870536595957091341269970575063427239201 : Int) * (92336986990564749801 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (6712410310691103783300483927009424136072872941668299207580174416907806835538380457281090706744149001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F00AtanP4 * (q11EdgeS002G035082F00AtanDown ^ 2)) = N3.frac (6712410310691103783300483927009424136072872941668299207580174416907806835538380457281090706744149001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6712410310691103783300483927009424136072872941668299207580174416907806835538380457281090706744149001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (6712410310691103783300483927009424136072872941668299207580174416907806835538380457281090706744149001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F00AtanP4 * (q11EdgeS002G035082F00AtanDown ^ 2)) = q11EdgeS002G035082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F00AtanDown ^ 2) 4 q11EdgeS002G035082F00AtanP4 q11EdgeS002G035082F00AtanP5 q11EdgeS002G035082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_36a6ecd0ca2f071c : q11EdgeS002G035082F00AtanP6 = N3.frac (619803743533617140334549712663062601480935129312720524741063331101436356996034480875351063452756176541655204496229098801) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G035082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F00AtanP6_exact : (q11EdgeS002G035082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G035082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G035082F00AtanP6 = N3.frac (619803743533617140334549712663062601480935129312720524741063331101436356996034480875351063452756176541655204496229098801) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_36a6ecd0ca2f071c
  have hBridge2 : q11EdgeS002G035082F00AtanP5 = N3.frac (6712410310691103783300483927009424136072872941668299207580174416907806835538380457281090706744149001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_47fd209193c1c59a
  have hBridge3 : q11EdgeS002G035082F00AtanDown = N3.frac (9609213651) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9609213651 : Int) * (9609213651 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (92336986990564749801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F00AtanDown ^ 2) = (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanDown) := pow_two q11EdgeS002G035082F00AtanDown
  have hBridge10 : (q11EdgeS002G035082F00AtanDown ^ 2) = N3.frac (92336986990564749801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6712410310691103783300483927009424136072872941668299207580174416907806835538380457281090706744149001 : Int) * (92336986990564749801 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (619803743533617140334549712663062601480935129312720524741063331101436356996034480875351063452756176541655204496229098801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F00AtanP5 * (q11EdgeS002G035082F00AtanDown ^ 2)) = N3.frac (619803743533617140334549712663062601480935129312720524741063331101436356996034480875351063452756176541655204496229098801) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (619803743533617140334549712663062601480935129312720524741063331101436356996034480875351063452756176541655204496229098801 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (619803743533617140334549712663062601480935129312720524741063331101436356996034480875351063452756176541655204496229098801 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F00AtanP5 * (q11EdgeS002G035082F00AtanDown ^ 2)) = q11EdgeS002G035082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F00AtanDown ^ 2) 5 q11EdgeS002G035082F00AtanP5 q11EdgeS002G035082F00AtanP6 q11EdgeS002G035082F00AtanP5_exact hBridge19
def q11EdgeS002G035082F00AtanSeries : QI := ⟨((2181241991564919979464639280277098945648702618736963687545460987214221132151422980431940216930332790817497487491481400040912919582198138105323351581 : Rat) / (5005 * 2 ^ 481)), ((2181241991593345095256581065768681768815683933259385478307450041983818591843753332446494415499634658547761010806199206279312045808452713114455216611 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS002G035082F00AtanShifted : QI := ⟨((2181241991564919979464639280277098945648702618736963687545460987214221132151422980431940216930332790817497487491481400040912919582198138105323351581 : Rat) / (5005 * 2 ^ 481)), ((2181241991593345095256581065768681768815683933259385478307450041983818591843753332446494415499634658547761010806199206279312045808452713114455216611 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS002G035082F00AtanPositive : QI := ⟨((894624822237078332788517682939088784221347921255126272671057716386396192946032359038551943134037967813817973108301221424361172546688865216981156563945833030265321 : Rat) / (95462799072265625 * 2 ^ 481)), ((894624822237620498848930763162837911310803149219023401050206321576863631945071649616322253614102953795135204167815182823343191286940043509924138974619897259841047 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS002G035082F00AtanValue : QI := ⟨((206295001365 : Rat) / 137438953472), ((825180005461 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9ba3d91a630cd389 : q11EdgeS002G035082F00AtanSeries.lo = N3.frac (2181241991564919979464639280277098945648702618736963687545460987214221132151422980431940216930332790817497487491481400040912919582198138105323351581) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G035082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34c5fcd5a3257654 : q11EdgeS002G035082F00AtanSeries.hi = N3.frac (2181241991593345095256581065768681768815683933259385478307450041983818591843753332446494415499634658547761010806199206279312045808452713114455216611) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G035082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F00AtanSeries_exact : atser q11EdgeS002G035082F00AtanRatio = q11EdgeS002G035082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G035082F00AtanRatio q11EdgeS002G035082F00AtanDown q11EdgeS002G035082F00AtanUp q11EdgeS002G035082F00AtanH0 q11EdgeS002G035082F00AtanP6 q11EdgeS002G035082F00AtanSeries
    q11EdgeS002G035082F00AtanDown_exact q11EdgeS002G035082F00AtanUp_exact q11EdgeS002G035082F00AtanH0_exact q11EdgeS002G035082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F00AtanDown = N3.frac (9609213651) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G035082F00AtanUp = N3.frac (76873709209) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G035082F00AtanH0 = N3.frac (924385168582148577369778287935935890586981468230097708074865294675107614479593194150542029271266458763442631307973) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_08dd591ddea1b5c4
  have hBridge7 : q11EdgeS002G035082F00AtanP6 = N3.frac (619803743533617140334549712663062601480935129312720524741063331101436356996034480875351063452756176541655204496229098801) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_36a6ecd0ca2f071c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (9609213651 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9609213651 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G035082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (9609213651 : Int) * (924385168582148577369778287935935890586981468230097708074865294675107614479593194150542029271266458763442631307973 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (8882614580721518424571903199277403773289264727400677705496808519578181698951352182158081816722695237608101512519934136739423 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanH0) = N3.frac (8882614580721518424571903199277403773289264727400677705496808519578181698951352182158081816722695237608101512519934136739423) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9609213651 : Int) * (619803743533617140334549712663062601480935129312720524741063331101436356996034480875351063452756176541655204496229098801 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (5955826593304136802310337805860028713618174660837244314289709001475455107354003886494121868347591845198639161180361234221996932451 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanP6) = N3.frac (5955826593304136802310337805860028713618174660837244314289709001475455107354003886494121868347591845198639161180361234221996932451) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5955826593304136802310337805860028713618174660837244314289709001475455107354003886494121868347591845198639161180361234221996932451 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (5955826593304136802310337805860028713618174660837244314289709001475455107354003886494121868347591845198639161180361234221996932451 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanP6) / (13 : Rat)) = N3.frac (5955826593304136802310337805860028713618174660837244314289709001475455107354003886494121868347591845198639161180361234221996932451) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((8882614580721518424571903199277403773289264727400677705496808519578181698951352182158081816722695237608101512519934136739423 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (5955826593304136802310337805860028713618174660837244314289709001475455107354003886494121868347591845198639161180361234221996932451 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2181241991564919979464639280277098945648702618736963687545460987214221132151422980431940216930332790817497487491481400040912919582198138105323351581 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanH0) - ((q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanP6) / (13 : Rat))) = N3.frac (2181241991564919979464639280277098945648702618736963687545460987214221132151422980431940216930332790817497487491481400040912919582198138105323351581) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((8882614580721518424571903199277403773289264727400677705496808519578181698951352182158081816722695237608101512519934136739423 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (5955826593304136802310337805860028713618174660837244314289709001475455107354003886494121868347591845198639161180361234221996932451 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2181241991564924565451116124462436724608813130959073173539949831892343135227354116532372879513325391291336115137202202993067028460348489042961338851 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanH0) + ((q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanP6) / (13 : Rat))) = N3.frac (2181241991564924565451116124462436724608813130959073173539949831892343135227354116532372879513325391291336115137202202993067028460348489042961338851) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((76873709209 : Int) * 137438953472 - (9609213651 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G035082F00AtanUp - q11EdgeS002G035082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((2181241991564924565451116124462436724608813130959073173539949831892343135227354116532372879513325391291336115137202202993067028460348489042961338851 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2181241991593345095256581065768681768815683933259385478307450041983818591843753332446494415499634658547761010806199206279312045808452713114455216611 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanH0) + ((q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G035082F00AtanUp - q11EdgeS002G035082F00AtanDown)) = N3.frac (2181241991593345095256581065768681768815683933259385478307450041983818591843753332446494415499634658547761010806199206279312045808452713114455216611) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G035082F00AtanSeries.lo = N3.frac (2181241991564919979464639280277098945648702618736963687545460987214221132151422980431940216930332790817497487491481400040912919582198138105323351581) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9ba3d91a630cd389
  have hBridge52 : q11EdgeS002G035082F00AtanSeries.hi = N3.frac (2181241991593345095256581065768681768815683933259385478307450041983818591843753332446494415499634658547761010806199206279312045808452713114455216611) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_34c5fcd5a3257654
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (2181241991564919979464639280277098945648702618736963687545460987214221132151422980431940216930332790817497487491481400040912919582198138105323351581 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2181241991564919979464639280277098945648702618736963687545460987214221132151422980431940216930332790817497487491481400040912919582198138105323351581 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanH0) - ((q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanP6) / (13 : Rat))) = q11EdgeS002G035082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (2181241991593345095256581065768681768815683933259385478307450041983818591843753332446494415499634658547761010806199206279312045808452713114455216611 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2181241991593345095256581065768681768815683933259385478307450041983818591843753332446494415499634658547761010806199206279312045808452713114455216611 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanH0) + ((q11EdgeS002G035082F00AtanDown * q11EdgeS002G035082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G035082F00AtanUp - q11EdgeS002G035082F00AtanDown)) = q11EdgeS002G035082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b51388d172383818 : q11EdgeS002G035082F00AtanShifted.lo = N3.frac (2181241991564919979464639280277098945648702618736963687545460987214221132151422980431940216930332790817497487491481400040912919582198138105323351581) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G035082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_12b5940bac595ecc : q11EdgeS002G035082F00AtanShifted.hi = N3.frac (2181241991593345095256581065768681768815683933259385478307450041983818591843753332446494415499634658547761010806199206279312045808452713114455216611) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G035082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F00AtanShifted_exact : atanS q11EdgeS002G035082F00AtanReduced = q11EdgeS002G035082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G035082F00AtanReduced q11EdgeS002G035082F00AtanRatio q11EdgeS002G035082F00AtanIndex q11EdgeS002G035082F00AtanSeries q11EdgeS002G035082F00AtanShifted
    q11EdgeS002G035082F00AtanIndex_exact q11EdgeS002G035082F00AtanRatio_exact q11EdgeS002G035082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F00AtanSeries.lo = N3.frac (2181241991564919979464639280277098945648702618736963687545460987214221132151422980431940216930332790817497487491481400040912919582198138105323351581) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9ba3d91a630cd389
  have hBridge5 : q11EdgeS002G035082F00AtanSeries.hi = N3.frac (2181241991593345095256581065768681768815683933259385478307450041983818591843753332446494415499634658547761010806199206279312045808452713114455216611) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_34c5fcd5a3257654
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (2181241991564919979464639280277098945648702618736963687545460987214221132151422980431940216930332790817497487491481400040912919582198138105323351581 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2181241991564919979464639280277098945648702618736963687545460987214221132151422980431940216930332790817497487491481400040912919582198138105323351581 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G035082F00AtanSeries.lo) = N3.frac (2181241991564919979464639280277098945648702618736963687545460987214221132151422980431940216930332790817497487491481400040912919582198138105323351581) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (2181241991593345095256581065768681768815683933259385478307450041983818591843753332446494415499634658547761010806199206279312045808452713114455216611 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2181241991593345095256581065768681768815683933259385478307450041983818591843753332446494415499634658547761010806199206279312045808452713114455216611 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G035082F00AtanSeries.hi) = N3.frac (2181241991593345095256581065768681768815683933259385478307450041983818591843753332446494415499634658547761010806199206279312045808452713114455216611) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G035082F00AtanShifted.lo = N3.frac (2181241991564919979464639280277098945648702618736963687545460987214221132151422980431940216930332790817497487491481400040912919582198138105323351581) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b51388d172383818
  have hBridge17 : q11EdgeS002G035082F00AtanShifted.hi = N3.frac (2181241991593345095256581065768681768815683933259385478307450041983818591843753332446494415499634658547761010806199206279312045808452713114455216611) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_12b5940bac595ecc
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (2181241991564919979464639280277098945648702618736963687545460987214221132151422980431940216930332790817497487491481400040912919582198138105323351581 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2181241991564919979464639280277098945648702618736963687545460987214221132151422980431940216930332790817497487491481400040912919582198138105323351581 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G035082F00AtanSeries.lo) = q11EdgeS002G035082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (2181241991593345095256581065768681768815683933259385478307450041983818591843753332446494415499634658547761010806199206279312045808452713114455216611 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2181241991593345095256581065768681768815683933259385478307450041983818591843753332446494415499634658547761010806199206279312045808452713114455216611 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G035082F00AtanSeries.hi) = q11EdgeS002G035082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G035082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c2101977bcadd106 : q11EdgeS002G035082F00AtanPositive.lo = N3.frac (894624822237078332788517682939088784221347921255126272671057716386396192946032359038551943134037967813817973108301221424361172546688865216981156563945833030265321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G035082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ddecd7a363b25c9 : q11EdgeS002G035082F00AtanPositive.hi = N3.frac (894624822237620498848930763162837911310803149219023401050206321576863631945071649616322253614102953795135204167815182823343191286940043509924138974619897259841047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G035082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F00AtanPositive_exact : atanP q11EdgeS002G035082F00AtanMagnitude = q11EdgeS002G035082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G035082F00AtanMagnitude q11EdgeS002G035082F00AtanReduced q11EdgeS002G035082F00AtanShifted q11EdgeS002G035082F00AtanPositive
    q11EdgeS002G035082F00AtanReduced_exact q11EdgeS002G035082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F00AtanMagnitude = N3.frac (692657038251363251681) (48427969650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48427969650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48427969649999999999 rfl
  have hInt7 : (1 : Int) * 48427969650000000000 < (692657038251363251681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644229068601363251680 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G035082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G035082F00AtanShifted.lo = N3.frac (2181241991564919979464639280277098945648702618736963687545460987214221132151422980431940216930332790817497487491481400040912919582198138105323351581) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b51388d172383818
  have hBridge24 : q11EdgeS002G035082F00AtanShifted.hi = N3.frac (2181241991593345095256581065768681768815683933259385478307450041983818591843753332446494415499634658547761010806199206279312045808452713114455216611) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_12b5940bac595ecc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (2181241991593345095256581065768681768815683933259385478307450041983818591843753332446494415499634658547761010806199206279312045808452713114455216611 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (894624822237078332788517682939088784221347921255126272671057716386396192946032359038551943134037967813817973108301221424361172546688865216981156563945833030265321 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082F00AtanShifted.hi) = N3.frac (894624822237078332788517682939088784221347921255126272671057716386396192946032359038551943134037967813817973108301221424361172546688865216981156563945833030265321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (2181241991564919979464639280277098945648702618736963687545460987214221132151422980431940216930332790817497487491481400040912919582198138105323351581 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (894624822237620498848930763162837911310803149219023401050206321576863631945071649616322253614102953795135204167815182823343191286940043509924138974619897259841047 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082F00AtanShifted.lo) = N3.frac (894624822237620498848930763162837911310803149219023401050206321576863631945071649616322253614102953795135204167815182823343191286940043509924138974619897259841047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G035082F00AtanPositive.lo = N3.frac (894624822237078332788517682939088784221347921255126272671057716386396192946032359038551943134037967813817973108301221424361172546688865216981156563945833030265321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c2101977bcadd106
  have hBridge46 : q11EdgeS002G035082F00AtanPositive.hi = N3.frac (894624822237620498848930763162837911310803149219023401050206321576863631945071649616322253614102953795135204167815182823343191286940043509924138974619897259841047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2ddecd7a363b25c9
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (894624822237078332788517682939088784221347921255126272671057716386396192946032359038551943134037967813817973108301221424361172546688865216981156563945833030265321 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (894624822237078332788517682939088784221347921255126272671057716386396192946032359038551943134037967813817973108301221424361172546688865216981156563945833030265321 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082F00AtanShifted.hi) = q11EdgeS002G035082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (894624822237620498848930763162837911310803149219023401050206321576863631945071649616322253614102953795135204167815182823343191286940043509924138974619897259841047 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (894624822237620498848930763162837911310803149219023401050206321576863631945071649616322253614102953795135204167815182823343191286940043509924138974619897259841047 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082F00AtanShifted.lo) = q11EdgeS002G035082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G035082F00AtanValue_exact : atanI q11EdgeS002G035082F00AtanArgument = q11EdgeS002G035082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G035082F00AtanArgument q11EdgeS002G035082F00AtanMagnitude q11EdgeS002G035082F00AtanPositive q11EdgeS002G035082F00AtanValue
    q11EdgeS002G035082F00AtanMagnitude_exact q11EdgeS002G035082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F00AtanArgument = N3.frac (692657038251363251681) (48427969650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48427969650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48427969649999999999 rfl
  have hInt7 : (0 : Int) * 48427969650000000000 ≤ (692657038251363251681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 692657038251363251681 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G035082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082F00AtanPositive.lo = N3.frac (894624822237078332788517682939088784221347921255126272671057716386396192946032359038551943134037967813817973108301221424361172546688865216981156563945833030265321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c2101977bcadd106
  have hBridge10 : q11EdgeS002G035082F00AtanPositive.hi = N3.frac (894624822237620498848930763162837911310803149219023401050206321576863631945071649616322253614102953795135204167815182823343191286940043509924138974619897259841047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2ddecd7a363b25c9
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1650360010920 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (894624822237078332788517682939088784221347921255126272671057716386396192946032359038551943134037967813817973108301221424361172546688865216981156563945833030265321 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 84441494997553356833408193640623838828943889066822635911747859799299755614338261980504139420814793840270747121386537082226548016499068707605908599329765873156096 rfl
  have hInt13 : (894624822237078332788517682939088784221347921255126272671057716386396192946032359038551943134037967813817973108301221424361172546688865216981156563945833030265321 : Int) * 1099511627776 < ((1650360010920 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 511580214228350769069335875844651329028101616610903370025831508140648728912979812387100385032645034180013287236166569133888149183316218613789291400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS002G035082F00AtanPositive.lo) = N3.frac (1650360010920) 1099511627776 := root129_rdn_cert (1650360010920 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1650360010922 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (894624822237620498848930763162837911310803149219023401050206321576863631945071649616322253614102953795135204167815182823343191286940043509924138974619897259841047 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 84537673381336222707141143741363534629584168158824019944984864019025754431513784194064349548084412703287541956583045314221826792419345302587587045711621990121471 rfl
  have hInt17 : (894624822237620498848930763162837911310803149219023401050206321576863631945071649616322253614102953795135204167815182823343191286940043509924138974619897259841047 : Int) * 1099511627776 ≤ (1650360010922 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 511484035844567903195602925743911633227461337518901985992594503920922730095804290173540174905375415316996492400970060901892870407395942018807612954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS002G035082F00AtanPositive.hi) = N3.frac (1650360010922) 1099511627776 := root129_rup_cert (1650360010922 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G035082F00AtanValue.lo = N3.frac (206295001365) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G035082F00AtanValue.hi = N3.frac (825180005461) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1650360010920 : Int) * 137438953472 = (206295001365 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G035082F00AtanPositive.lo) = q11EdgeS002G035082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1650360010922 : Int) * 549755813888 = (825180005461 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G035082F00AtanPositive.hi) = q11EdgeS002G035082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G035082F00 : EV := ⟨⟨((531226312643 : Rat) / 1099511627776), ((531226312647 : Rat) / 1099511627776)⟩, ⟨((2336339948117 : Rat) / 2199023255552), ((2336339948119 : Rat) / 2199023255552)⟩, ⟨((206295001365 : Rat) / 137438953472), ((825180005461 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G035082F00AtU_exact : edge q11EdgeS002G035082F00U q11EdgeS002G035082Y = q11EdgeS002G035082F00 := by
  refine q11Edge082_exact q11EdgeS002G035082F00U q11EdgeS002G035082Y q11EdgeS002G035082F00LogArgument q11EdgeS002G035082F00AtanArgument q11EdgeS002G035082F00LogValue q11EdgeS002G035082F00AtanValue q11EdgeS002G035082F00
    q11EdgeS002G035082F00LogArgument_exact q11EdgeS002G035082F00AtanArgument_exact q11EdgeS002G035082F00LogValue_exact q11EdgeS002G035082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F00U = N3.frac (14545797803278628285301) (5039444834987502245000) := rfl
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
  have hInt18 : (0 : Int) * 5039444834987502245000 ≤ (14545797803278628285301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14545797803278628285301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G035082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007888966997500449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007888966997500448 rfl
  have hInt22 : (0 : Int) * 1007888966997500449 ≤ (203397472530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203397472530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G035082F00LogValue.lo = N3.frac (2336339948117) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G035082F00LogValue.hi = N3.frac (2336339948119) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2336339948117 : Int) * (2199023255552 : Int) = (2336339948117 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F00LogValue.lo) = N3.frac (2336339948117) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2336339948119 : Int) * (2199023255552 : Int) = (2336339948119 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F00LogValue.hi) = N3.frac (2336339948119) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G035082F00AtanValue.lo = N3.frac (206295001365) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G035082F00AtanValue.hi = N3.frac (825180005461) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2336339948117 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (137316692565 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F00LogValue.lo) - (1 : Rat)) = N3.frac (137316692565) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2216371277441785724006561742848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14545797803278628285301 : Int) * (137316692565 : Int) * (2216371277441785724006561742848000 : Int) = (399476169013092749857518105097413 : Int) * 5039444834987502245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F00LogValue.lo) - (1 : Rat))) = N3.frac (399476169013092749857518105097413) (2216371277441785724006561742848000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1082212537813371935550078976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (203397472530000000 : Int) * (206295001365 : Int) * (1082212537813371935550078976 : Int) = (327811577134483593776953125 : Int) * 1007888966997500449 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G035082Y * q11EdgeS002G035082F00AtanValue.lo) = N3.frac (327811577134483593776953125) (1082212537813371935550078976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2216371277441785724006561742848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1082212537813371935550078976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2216371277441785724006561742848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((399476169013092749857518105097413 : Int) * 1082212537813371935550078976 + (327811577134483593776953125 : Int) * 2216371277441785724006561742848000) * (2216371277441785724006561742848000 : Int) = (1070834278984515149912718105097413 : Int) * 2216371277441785724006561742848000 * 1082212537813371935550078976 := rfl
  have hBridge57 : ((q11EdgeS002G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F00AtanValue.lo)) = N3.frac (1070834278984515149912718105097413) (2216371277441785724006561742848000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2336339948119 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (137316692567 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F00LogValue.hi) - (1 : Rat)) = N3.frac (137316692567) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11081856387208928620032808714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14545797803278628285301 : Int) * (137316692567 : Int) * (11081856387208928620032808714240000 : Int) = (1997380845094555344894147782057667 : Int) * 5039444834987502245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F00LogValue.hi) - (1 : Rat))) = N3.frac (1997380845094555344894147782057667) (11081856387208928620032808714240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4328850151253487742200315904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (203397472530000000 : Int) * (825180005461 : Int) * (4328850151253487742200315904 : Int) = (1311246308539523417861953125 : Int) * 1007888966997500449 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G035082Y * q11EdgeS002G035082F00AtanValue.hi) = N3.frac (1311246308539523417861953125) (4328850151253487742200315904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11081856387208928620032808714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4328850151253487742200315904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11081856387208928620032808714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1997380845094555344894147782057667 : Int) * 4328850151253487742200315904 + (1311246308539523417861953125 : Int) * 11081856387208928620032808714240000) * (11081856387208928620032808714240000 : Int) = (5354171394955735294620747782057667 : Int) * 11081856387208928620032808714240000 * 4328850151253487742200315904 := rfl
  have hBridge77 : ((q11EdgeS002G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F00AtanValue.hi)) = N3.frac (5354171394955735294620747782057667) (11081856387208928620032808714240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2216371277441785724006561742848000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (531226312643 : Int) * 2216371277441785724006561742848000 ≤ (1070834278984515149912718105097413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1348204525341469070628193449279488 rfl
  have hInt80 : (1070834278984515149912718105097413 : Int) * 1099511627776 < ((531226312643 : Int)+1) * 2216371277441785724006561742848000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 868166752100316653378368293568511 rfl
  have hBridge81 : (rdn ((q11EdgeS002G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F00AtanValue.lo))) = N3.frac (531226312643) 1099511627776 := root129_rdn_cert (531226312643 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11081856387208928620032808714240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((531226312647 : Int)-1) * 11081856387208928620032808714240000 < (5354171394955735294620747782057667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9954758827187149624195617591918591 rfl
  have hInt84 : (5354171394955735294620747782057667 : Int) * 1099511627776 ≤ (531226312647 : Int) * 11081856387208928620032808714240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1127097560021778995837191122321408 rfl
  have hBridge85 : (rup ((q11EdgeS002G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F00AtanValue.hi))) = N3.frac (531226312647) 1099511627776 := root129_rup_cert (531226312647 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G035082F00.g.lo = N3.frac (531226312643) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (531226312643 : Int) * 1099511627776 = (531226312643 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F00AtanValue.lo))) = q11EdgeS002G035082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G035082F00.g.hi = N3.frac (531226312647) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (531226312647 : Int) * 1099511627776 = (531226312647 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F00AtanValue.hi))) = q11EdgeS002G035082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G035082F00.l.lo = N3.frac (2336339948117) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2336339948117 : Int) * 2199023255552 = (2336339948117 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F00LogValue.lo) = q11EdgeS002G035082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G035082F00.l.hi = N3.frac (2336339948119) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2336339948119 : Int) * 2199023255552 = (2336339948119 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F00LogValue.hi) = q11EdgeS002G035082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G035082F00.a.lo = N3.frac (206295001365) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (206295001365 : Int) * 137438953472 = (206295001365 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G035082F00AtanValue.lo = q11EdgeS002G035082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G035082F00.a.hi = N3.frac (825180005461) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (825180005461 : Int) * 549755813888 = (825180005461 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G035082F00AtanValue.hi = q11EdgeS002G035082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G035082F00_exact : edge (q11EdgeS002G035082X + frequencyEdge 0) q11EdgeS002G035082Y = q11EdgeS002G035082F00 := by
  rw [q11EdgeS002G035082F00U_exact]
  exact q11EdgeS002G035082F00AtU_exact

end Li2Lean.P0.Q11Data
end
