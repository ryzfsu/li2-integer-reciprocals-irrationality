/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G021.Coordinates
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
def q11EdgeS002G021082F04U : Rat := ((34664345267561664396421 : Rat) / 5030425598317546645000)
def q11EdgeS002G021082F04LogArgument : Rat := ((1202414607229409990217975373073020966237609241 : Rat) / 25305181700208447147234873291750756025000000)
def q11EdgeS002G021082F04AtanArgument : Rat := ((34664345267561664396421 : Rat) / 893182176650000000000)
theorem q11EdgeS002G021082F04U_exact : q11EdgeS002G021082X + frequencyEdge 4 = q11EdgeS002G021082F04U := by
  have hBridge1 : q11EdgeS002G021082X = N3.frac (12027430075132704493921) (5030425598317546645000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027430075132704493921 : Int) * 2 + (9 : Int) * 5030425598317546645000) * (5030425598317546645000 : Int) = (34664345267561664396421 : Int) * 5030425598317546645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G021082X + frequencyEdge 4) = N3.frac (34664345267561664396421) (5030425598317546645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G021082F04U = N3.frac (34664345267561664396421) (5030425598317546645000) := rfl
  have hInt9 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34664345267561664396421 : Int) * 5030425598317546645000 = (34664345267561664396421 : Int) * 5030425598317546645000 := rfl
  have hBridge12 : (q11EdgeS002G021082X + frequencyEdge 4) = q11EdgeS002G021082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G021082F04LogArgument_exact : q11EdgeS002G021082F04U ^ 2 + q11EdgeS002G021082Y ^ 2 = q11EdgeS002G021082F04LogArgument := by
  have hBridge1 : q11EdgeS002G021082F04U = N3.frac (34664345267561664396421) (5030425598317546645000) := rfl
  have hInt2 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34664345267561664396421 : Int) * (34664345267561664396421 : Int) * (25305181700208447147234873291750756025000000 : Int) = (1201616832828724758412752873073020966237609241 : Int) * 5030425598317546645000 * 5030425598317546645000 := rfl
  have hBridge6 : (q11EdgeS002G021082F04U * q11EdgeS002G021082F04U) = N3.frac (1201616832828724758412752873073020966237609241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F04U ^ 2) = (q11EdgeS002G021082F04U * q11EdgeS002G021082F04U) := pow_two q11EdgeS002G021082F04U
  have hBridge8 : (q11EdgeS002G021082F04U ^ 2) = N3.frac (1201616832828724758412752873073020966237609241) (25305181700208447147234873291750756025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt10 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012207268008337885889394931670030241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178636435330000000 : Int) * (178636435330000000 : Int) * (1012207268008337885889394931670030241 : Int) = (31910976027409272208900000000000000 : Int) * 1006085119663509329 * 1006085119663509329 := rfl
  have hBridge14 : (q11EdgeS002G021082Y * q11EdgeS002G021082Y) = N3.frac (31910976027409272208900000000000000) (1012207268008337885889394931670030241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G021082Y ^ 2) = (q11EdgeS002G021082Y * q11EdgeS002G021082Y) := pow_two q11EdgeS002G021082Y
  have hBridge16 : (q11EdgeS002G021082Y ^ 2) = N3.frac (31910976027409272208900000000000000) (1012207268008337885889394931670030241) := hBridge15.trans hBridge14
  have hInt17 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012207268008337885889394931670030241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1201616832828724758412752873073020966237609241 : Int) * 1012207268008337885889394931670030241 + (31910976027409272208900000000000000 : Int) * 25305181700208447147234873291750756025000000) * (25305181700208447147234873291750756025000000 : Int) = (1202414607229409990217975373073020966237609241 : Int) * 25305181700208447147234873291750756025000000 * 1012207268008337885889394931670030241 := rfl
  have hBridge21 : ((q11EdgeS002G021082F04U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = N3.frac (1202414607229409990217975373073020966237609241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G021082F04LogArgument = N3.frac (1202414607229409990217975373073020966237609241) (25305181700208447147234873291750756025000000) := rfl
  have hInt23 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1202414607229409990217975373073020966237609241 : Int) * 25305181700208447147234873291750756025000000 = (1202414607229409990217975373073020966237609241 : Int) * 25305181700208447147234873291750756025000000 := rfl
  have hBridge26 : ((q11EdgeS002G021082F04U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = q11EdgeS002G021082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G021082F04AtanArgument_exact : q11EdgeS002G021082F04U / q11EdgeS002G021082Y = q11EdgeS002G021082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G021082F04U = N3.frac (34664345267561664396421) (5030425598317546645000) := rfl
  have hBridge2 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (178636435330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34664345267561664396421 : Int) * 1006085119663509329 * (893182176650000000000 : Int) = (34664345267561664396421 : Int) * 5030425598317546645000 * (178636435330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G021082F04U / q11EdgeS002G021082Y) = N3.frac (34664345267561664396421) (893182176650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G021082F04AtanArgument = N3.frac (34664345267561664396421) (893182176650000000000) := rfl
  have hInt10 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34664345267561664396421 : Int) * 893182176650000000000 = (34664345267561664396421 : Int) * 893182176650000000000 := rfl
  have hBridge13 : (q11EdgeS002G021082F04U / q11EdgeS002G021082Y) = q11EdgeS002G021082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G021082F04LogK : Int := 6
def q11EdgeS002G021082F04LogDown : Rat := ((816327892913 : Rat) / 1099511627776)
def q11EdgeS002G021082F04LogUp : Rat := ((408163946457 : Rat) / 549755813888)
def q11EdgeS002G021082F04LogY : Rat := ((-283183734863 : Rat) / 1915839520689)
theorem q11EdgeS002G021082F04LogK_exact : logRed q11EdgeS002G021082F04LogArgument = q11EdgeS002G021082F04LogK := by
  have hBridge1 : q11EdgeS002G021082F04LogArgument = N3.frac (1202414607229409990217975373073020966237609241) (25305181700208447147234873291750756025000000) := rfl
  have hInt2 : (25305181700208447147234873291750756025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4651884518120717720414596126990510967895639 : Int) * 1202414607229409990217975373073020966237609241 + (221041443685291558281543597483176762178766246 : Int) * 25305181700208447147234873291750756025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G021082F04LogArgument.num = (1202414607229409990217975373073020966237609241 : Int) ∧ q11EdgeS002G021082F04LogArgument.den = (25305181700208447147234873291750756025000000 : Nat) := N3.canonical hInt2 (-4651884518120717720414596126990510967895639) (221041443685291558281543597483176762178766246) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1202414607229409990217975373073020966237609241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1202414607229409990217975373073020966237609241 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1202414607229409990217975373073020966237609241 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25305181700208447147234873291750756025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25305181700208447147234873291750756025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25305181700208447147234873291750756025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (809765814406670308711515945336024192800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1202414607229409990217975373073020966237609241 : Int) * 1 * (809765814406670308711515945336024192800000000 : Int) = (1202414607229409990217975373073020966237609241 : Int) * 25305181700208447147234873291750756025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G021082F04LogArgument / pow2z (5 : Int)) = N3.frac (1202414607229409990217975373073020966237609241) (809765814406670308711515945336024192800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (809765814406670308711515945336024192800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 809765814406670308711515945336024192799999999 rfl
  have hInt41 : (4 : Int) * 809765814406670308711515945336024192800000000 < (1202414607229409990217975373073020966237609241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 368180564061548735807862337874966127512827722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G021082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G021082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G021082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1202414607229409990217975373073020966237609241 : Int) - (Nat.log2 25305181700208447147234873291750756025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G021082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G021082F04LogDown_exact : rdn (q11EdgeS002G021082F04LogArgument / pow2z q11EdgeS002G021082F04LogK) = q11EdgeS002G021082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G021082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G021082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F04LogArgument = N3.frac (1202414607229409990217975373073020966237609241) (25305181700208447147234873291750756025000000) := rfl
  have hInt10 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1619531628813340617423031890672048385600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1202414607229409990217975373073020966237609241 : Int) * 1 * (1619531628813340617423031890672048385600000000 : Int) = (1202414607229409990217975373073020966237609241 : Int) * 25305181700208447147234873291750756025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F04LogArgument / pow2z q11EdgeS002G021082F04LogK) = N3.frac (1202414607229409990217975373073020966237609241) (1619531628813340617423031890672048385600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1619531628813340617423031890672048385600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (816327892913 : Int) * 1619531628813340617423031890672048385600000000 ≤ (1202414607229409990217975373073020966237609241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1295090999140260234282323775258743709729878016 rfl
  have hInt18 : (1202414607229409990217975373073020966237609241 : Int) * 1099511627776 < ((816327892913 : Int)+1) * 1619531628813340617423031890672048385600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 324440629673080383140708115413304675870121983 rfl
  have hBridge19 : (rdn (q11EdgeS002G021082F04LogArgument / pow2z q11EdgeS002G021082F04LogK)) = N3.frac (816327892913) 1099511627776 := root129_rdn_cert (816327892913 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082F04LogDown = N3.frac (816327892913) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816327892913 : Int) * 1099511627776 = (816327892913 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G021082F04LogArgument / pow2z q11EdgeS002G021082F04LogK)) = q11EdgeS002G021082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082F04LogUp_exact : rup (q11EdgeS002G021082F04LogArgument / pow2z q11EdgeS002G021082F04LogK) = q11EdgeS002G021082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G021082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G021082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F04LogArgument = N3.frac (1202414607229409990217975373073020966237609241) (25305181700208447147234873291750756025000000) := rfl
  have hInt10 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1619531628813340617423031890672048385600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1202414607229409990217975373073020966237609241 : Int) * 1 * (1619531628813340617423031890672048385600000000 : Int) = (1202414607229409990217975373073020966237609241 : Int) * 25305181700208447147234873291750756025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F04LogArgument / pow2z q11EdgeS002G021082F04LogK) = N3.frac (1202414607229409990217975373073020966237609241) (1619531628813340617423031890672048385600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1619531628813340617423031890672048385600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((816327892914 : Int)-1) * 1619531628813340617423031890672048385600000000 < (1202414607229409990217975373073020966237609241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1295090999140260234282323775258743709729878015 rfl
  have hInt18 : (1202414607229409990217975373073020966237609241 : Int) * 1099511627776 ≤ (816327892914 : Int) * 1619531628813340617423031890672048385600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 324440629673080383140708115413304675870121984 rfl
  have hBridge19 : (rup (q11EdgeS002G021082F04LogArgument / pow2z q11EdgeS002G021082F04LogK)) = N3.frac (816327892914) 1099511627776 := root129_rup_cert (816327892914 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082F04LogUp = N3.frac (408163946457) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816327892914 : Int) * 549755813888 = (408163946457 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G021082F04LogArgument / pow2z q11EdgeS002G021082F04LogK)) = q11EdgeS002G021082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082F04LogY_exact : logCoordinate q11EdgeS002G021082F04LogDown = q11EdgeS002G021082F04LogY := by
  have hBridge1 : q11EdgeS002G021082F04LogDown = N3.frac (816327892913) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((816327892913 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-283183734863 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G021082F04LogDown - (1 : Rat)) = N3.frac (-283183734863) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((816327892913 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1915839520689 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G021082F04LogDown + (1 : Rat)) = N3.frac (1915839520689) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-283183734863 : Int) * 1099511627776 * (1915839520689 : Int) = (-283183734863 : Int) * 1099511627776 * (1915839520689 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G021082F04LogDown - (1 : Rat)) / (q11EdgeS002G021082F04LogDown + (1 : Rat))) = N3.frac (-283183734863) (1915839520689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G021082F04LogDown = ((q11EdgeS002G021082F04LogDown - (1 : Rat)) / (q11EdgeS002G021082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G021082F04LogDown = N3.frac (-283183734863) (1915839520689) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G021082F04LogY = N3.frac (-283183734863) (1915839520689) := rfl
  have hInt23 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-283183734863 : Int) * 1915839520689 = (-283183734863 : Int) * 1915839520689 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G021082F04LogDown = q11EdgeS002G021082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G021082F04LogH0 : Rat := ((86123957023604760776059346285148029093189959027528063426199240453995935642541460472169470779713782172611548065677067680154244 : Rat) / 85493038566549713401260398051697136323110723157475855016199896072855857627768425335629317646972115534970853833540466126158795)
def q11EdgeS002G021082F04LogH1 : Rat := ((7867497651871126694628452126872913096675443678094867357539037262763554234976397357362608308980837721 : Rat) / 23292306553515489706057965476726929735339685522092827831520517393684675456484822377607840070089364395)
def q11EdgeS002G021082F04LogH2 : Rat := ((1289332381418762111265772444134806489632029890203098282132363131505594888224 : Rat) / 6345914868385708557618240599532674952588355951453053321494196596798060377995)
def q11EdgeS002G021082F04LogH3 : Rat := ((50252268362458484746562088854736433346732741945725 : Rat) / 345784866125427059333329733167372949717370877727919)
def q11EdgeS002G021082F04LogH4 : Rat := ((1522095889207075954964476 : Rat) / 13458283919790809949793977)
def q11EdgeS002G021082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082F04LogP1 : Rat := ((80193027690957881628769 : Rat) / 3670441069033857259034721)
def q11EdgeS002G021082F04LogP2 : Rat := ((6430921690242737592060146972441953152328455361 : Rat) / 13472137641250404909090768824702842196780683547841)
def q11EdgeS002G021082F04LogP3 : Rat := ((515715081184017520284618894286163254726534830982461920876060589880609 : Rat) / 49448687286122404345077199476877986643545630790543272635019713741283587361)
def q11EdgeS002G021082F04LogP4 : Rat := ((41356753786034508991574863437928735913062792964743330146769406691655692652278378668169640321 : Rat) / 181498492624796023683568562156313738197452094977346710375484551119620847712868745799541610935761281)
def q11EdgeS002G021082F04LogP5 : Rat := ((3316523301571592589534082243184278621211263913418552920711131370341832831915552484763948566796762368536676375994849 : Rat) / 666179521297789974555275828974263399920343297330980688437921268100175513982611106511397280366016484688084575326289346437601)
def q11EdgeS002G021082F04LogP6 : Rat := ((265962044960637781791865200013538366405408866303371927999352608939564045685926781925655619751236775332066699331293534960520600212874210881 : Rat) / 2445172674320723514160355123745258476355754439425648646783722940942513798908888701867039474180757461732585340114978964587321728686651676793318944321)
theorem q11EdgeS002G021082F04LogH6_exact : hsum (q11EdgeS002G021082F04LogY ^ 2) 6 0 = q11EdgeS002G021082F04LogH6 := by
  have hBridge1 : q11EdgeS002G021082F04LogY = N3.frac (-283183734863) (1915839520689) := rfl
  have hInt2 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283183734863 : Int) * (-283183734863 : Int) * (3670441069033857259034721 : Int) = (80193027690957881628769 : Int) * 1915839520689 * 1915839520689 := rfl
  have hBridge6 : (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) = N3.frac (80193027690957881628769) (3670441069033857259034721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F04LogY ^ 2) = (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) := pow_two q11EdgeS002G021082F04LogY
  have hBridge8 : (q11EdgeS002G021082F04LogY ^ 2) = N3.frac (80193027690957881628769) (3670441069033857259034721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G021082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G021082F04LogH5_exact : hsum (q11EdgeS002G021082F04LogY ^ 2) 5 1 = q11EdgeS002G021082F04LogH5 := by
  have hBridge1 : q11EdgeS002G021082F04LogY = N3.frac (-283183734863) (1915839520689) := rfl
  have hInt2 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283183734863 : Int) * (-283183734863 : Int) * (3670441069033857259034721 : Int) = (80193027690957881628769 : Int) * 1915839520689 * 1915839520689 := rfl
  have hBridge6 : (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) = N3.frac (80193027690957881628769) (3670441069033857259034721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F04LogY ^ 2) = (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) := pow_two q11EdgeS002G021082F04LogY
  have hBridge8 : (q11EdgeS002G021082F04LogY ^ 2) = N3.frac (80193027690957881628769) (3670441069033857259034721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80193027690957881628769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3670441069033857259034721 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G021082F04LogY ^ 2) * q11EdgeS002G021082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082F04LogY ^ 2) * q11EdgeS002G021082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082F04LogY ^ 2) * q11EdgeS002G021082F04LogH6)) = q11EdgeS002G021082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F04LogY ^ 2) 5 0 q11EdgeS002G021082F04LogH6 q11EdgeS002G021082F04LogH5 q11EdgeS002G021082F04LogH6_exact hBridge32
theorem q11EdgeS002G021082F04LogH4_exact : hsum (q11EdgeS002G021082F04LogY ^ 2) 4 2 = q11EdgeS002G021082F04LogH4 := by
  have hBridge1 : q11EdgeS002G021082F04LogY = N3.frac (-283183734863) (1915839520689) := rfl
  have hInt2 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283183734863 : Int) * (-283183734863 : Int) * (3670441069033857259034721 : Int) = (80193027690957881628769 : Int) * 1915839520689 * 1915839520689 := rfl
  have hBridge6 : (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) = N3.frac (80193027690957881628769) (3670441069033857259034721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F04LogY ^ 2) = (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) := pow_two q11EdgeS002G021082F04LogY
  have hBridge8 : (q11EdgeS002G021082F04LogY ^ 2) = N3.frac (80193027690957881628769) (3670441069033857259034721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F04LogH4 = N3.frac (1522095889207075954964476) (13458283919790809949793977) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40374851759372429849381931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80193027690957881628769 : Int) * (1 : Int) * (40374851759372429849381931 : Int) = (80193027690957881628769 : Int) * 3670441069033857259034721 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G021082F04LogY ^ 2) * q11EdgeS002G021082F04LogH5) = N3.frac (80193027690957881628769) (40374851759372429849381931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40374851759372429849381931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13458283919790809949793977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40374851759372429849381931 + (80193027690957881628769 : Int) * 9) * (13458283919790809949793977 : Int) = (1522095889207075954964476 : Int) * 9 * 40374851759372429849381931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082F04LogY ^ 2) * q11EdgeS002G021082F04LogH5)) = N3.frac (1522095889207075954964476) (13458283919790809949793977) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13458283919790809949793977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13458283919790809949793977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1522095889207075954964476 : Int) * 13458283919790809949793977 = (1522095889207075954964476 : Int) * 13458283919790809949793977 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082F04LogY ^ 2) * q11EdgeS002G021082F04LogH5)) = q11EdgeS002G021082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F04LogY ^ 2) 4 1 q11EdgeS002G021082F04LogH5 q11EdgeS002G021082F04LogH4 q11EdgeS002G021082F04LogH5_exact hBridge32
theorem q11EdgeS002G021082F04LogH3_exact : hsum (q11EdgeS002G021082F04LogY ^ 2) 3 3 = q11EdgeS002G021082F04LogH3 := by
  have hBridge1 : q11EdgeS002G021082F04LogY = N3.frac (-283183734863) (1915839520689) := rfl
  have hInt2 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283183734863 : Int) * (-283183734863 : Int) * (3670441069033857259034721 : Int) = (80193027690957881628769 : Int) * 1915839520689 * 1915839520689 := rfl
  have hBridge6 : (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) = N3.frac (80193027690957881628769) (3670441069033857259034721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F04LogY ^ 2) = (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) := pow_two q11EdgeS002G021082F04LogY
  have hBridge8 : (q11EdgeS002G021082F04LogY ^ 2) = N3.frac (80193027690957881628769) (3670441069033857259034721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F04LogH3 = N3.frac (50252268362458484746562088854736433346732741945725) (345784866125427059333329733167372949717370877727919) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F04LogH4 = N3.frac (1522095889207075954964476) (13458283919790809949793977) := rfl
  have hInt19 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13458283919790809949793977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49397838017918151333332819023910421388195839675417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80193027690957881628769 : Int) * (1522095889207075954964476 : Int) * (49397838017918151333332819023910421388195839675417 : Int) = (122061477791476201889895690118001708362414610044 : Int) * 3670441069033857259034721 * 13458283919790809949793977 := rfl
  have hBridge23 : ((q11EdgeS002G021082F04LogY ^ 2) * q11EdgeS002G021082F04LogH4) = N3.frac (122061477791476201889895690118001708362414610044) (49397838017918151333332819023910421388195839675417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49397838017918151333332819023910421388195839675417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (345784866125427059333329733167372949717370877727919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49397838017918151333332819023910421388195839675417 + (122061477791476201889895690118001708362414610044 : Int) * 7) * (345784866125427059333329733167372949717370877727919 : Int) = (50252268362458484746562088854736433346732741945725 : Int) * 7 * 49397838017918151333332819023910421388195839675417 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082F04LogY ^ 2) * q11EdgeS002G021082F04LogH4)) = N3.frac (50252268362458484746562088854736433346732741945725) (345784866125427059333329733167372949717370877727919) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (345784866125427059333329733167372949717370877727919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (345784866125427059333329733167372949717370877727919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50252268362458484746562088854736433346732741945725 : Int) * 345784866125427059333329733167372949717370877727919 = (50252268362458484746562088854736433346732741945725 : Int) * 345784866125427059333329733167372949717370877727919 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082F04LogY ^ 2) * q11EdgeS002G021082F04LogH4)) = q11EdgeS002G021082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F04LogY ^ 2) 3 2 q11EdgeS002G021082F04LogH4 q11EdgeS002G021082F04LogH3 q11EdgeS002G021082F04LogH4_exact hBridge32
theorem q11EdgeS002G021082F04LogH2_exact : hsum (q11EdgeS002G021082F04LogY ^ 2) 2 4 = q11EdgeS002G021082F04LogH2 := by
  have hBridge1 : q11EdgeS002G021082F04LogY = N3.frac (-283183734863) (1915839520689) := rfl
  have hInt2 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283183734863 : Int) * (-283183734863 : Int) * (3670441069033857259034721 : Int) = (80193027690957881628769 : Int) * 1915839520689 * 1915839520689 := rfl
  have hBridge6 : (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) = N3.frac (80193027690957881628769) (3670441069033857259034721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F04LogY ^ 2) = (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) := pow_two q11EdgeS002G021082F04LogY
  have hBridge8 : (q11EdgeS002G021082F04LogY ^ 2) = N3.frac (80193027690957881628769) (3670441069033857259034721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F04LogH2 = N3.frac (1289332381418762111265772444134806489632029890203098282132363131505594888224) (6345914868385708557618240599532674952588355951453053321494196596798060377995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F04LogH3 = N3.frac (50252268362458484746562088854736433346732741945725) (345784866125427059333329733167372949717370877727919) := rfl
  have hInt19 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (345784866125427059333329733167372949717370877727919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1269182973677141711523648119906534990517671190290610664298839319359612075599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80193027690957881628769 : Int) * (50252268362458484746562088854736433346732741945725 : Int) * (1269182973677141711523648119906534990517671190290610664298839319359612075599 : Int) = (4029881548324079948424864845654299822871739982497523566704762429196562525 : Int) * 3670441069033857259034721 * 345784866125427059333329733167372949717370877727919 := rfl
  have hBridge23 : ((q11EdgeS002G021082F04LogY ^ 2) * q11EdgeS002G021082F04LogH3) = N3.frac (4029881548324079948424864845654299822871739982497523566704762429196562525) (1269182973677141711523648119906534990517671190290610664298839319359612075599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1269182973677141711523648119906534990517671190290610664298839319359612075599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6345914868385708557618240599532674952588355951453053321494196596798060377995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1269182973677141711523648119906534990517671190290610664298839319359612075599 + (4029881548324079948424864845654299822871739982497523566704762429196562525 : Int) * 5) * (6345914868385708557618240599532674952588355951453053321494196596798060377995 : Int) = (1289332381418762111265772444134806489632029890203098282132363131505594888224 : Int) * 5 * 1269182973677141711523648119906534990517671190290610664298839319359612075599 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082F04LogY ^ 2) * q11EdgeS002G021082F04LogH3)) = N3.frac (1289332381418762111265772444134806489632029890203098282132363131505594888224) (6345914868385708557618240599532674952588355951453053321494196596798060377995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6345914868385708557618240599532674952588355951453053321494196596798060377995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6345914868385708557618240599532674952588355951453053321494196596798060377995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1289332381418762111265772444134806489632029890203098282132363131505594888224 : Int) * 6345914868385708557618240599532674952588355951453053321494196596798060377995 = (1289332381418762111265772444134806489632029890203098282132363131505594888224 : Int) * 6345914868385708557618240599532674952588355951453053321494196596798060377995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082F04LogY ^ 2) * q11EdgeS002G021082F04LogH3)) = q11EdgeS002G021082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F04LogY ^ 2) 2 3 q11EdgeS002G021082F04LogH3 q11EdgeS002G021082F04LogH2 q11EdgeS002G021082F04LogH3_exact hBridge32
theorem q11EdgeS002G021082F04LogH1_exact : hsum (q11EdgeS002G021082F04LogY ^ 2) 1 5 = q11EdgeS002G021082F04LogH1 := by
  have hBridge1 : q11EdgeS002G021082F04LogY = N3.frac (-283183734863) (1915839520689) := rfl
  have hInt2 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283183734863 : Int) * (-283183734863 : Int) * (3670441069033857259034721 : Int) = (80193027690957881628769 : Int) * 1915839520689 * 1915839520689 := rfl
  have hBridge6 : (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) = N3.frac (80193027690957881628769) (3670441069033857259034721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F04LogY ^ 2) = (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) := pow_two q11EdgeS002G021082F04LogY
  have hBridge8 : (q11EdgeS002G021082F04LogY ^ 2) = N3.frac (80193027690957881628769) (3670441069033857259034721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F04LogH1 = N3.frac (7867497651871126694628452126872913096675443678094867357539037262763554234976397357362608308980837721) (23292306553515489706057965476726929735339685522092827831520517393684675456484822377607840070089364395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F04LogH2 = N3.frac (1289332381418762111265772444134806489632029890203098282132363131505594888224) (6345914868385708557618240599532674952588355951453053321494196596798060377995) := rfl
  have hInt19 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6345914868385708557618240599532674952588355951453053321494196596798060377995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23292306553515489706057965476726929735339685522092827831520517393684675456484822377607840070089364395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80193027690957881628769 : Int) * (1289332381418762111265772444134806489632029890203098282132363131505594888224 : Int) * (23292306553515489706057965476726929735339685522092827831520517393684675456484822377607840070089364395 : Int) = (103395467365963459275796967963936518228881837397258080365531464868662416148123231493328285617716256 : Int) * 3670441069033857259034721 * 6345914868385708557618240599532674952588355951453053321494196596798060377995 := rfl
  have hBridge23 : ((q11EdgeS002G021082F04LogY ^ 2) * q11EdgeS002G021082F04LogH2) = N3.frac (103395467365963459275796967963936518228881837397258080365531464868662416148123231493328285617716256) (23292306553515489706057965476726929735339685522092827831520517393684675456484822377607840070089364395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23292306553515489706057965476726929735339685522092827831520517393684675456484822377607840070089364395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23292306553515489706057965476726929735339685522092827831520517393684675456484822377607840070089364395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23292306553515489706057965476726929735339685522092827831520517393684675456484822377607840070089364395 + (103395467365963459275796967963936518228881837397258080365531464868662416148123231493328285617716256 : Int) * 3) * (23292306553515489706057965476726929735339685522092827831520517393684675456484822377607840070089364395 : Int) = (7867497651871126694628452126872913096675443678094867357539037262763554234976397357362608308980837721 : Int) * 3 * 23292306553515489706057965476726929735339685522092827831520517393684675456484822377607840070089364395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082F04LogY ^ 2) * q11EdgeS002G021082F04LogH2)) = N3.frac (7867497651871126694628452126872913096675443678094867357539037262763554234976397357362608308980837721) (23292306553515489706057965476726929735339685522092827831520517393684675456484822377607840070089364395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23292306553515489706057965476726929735339685522092827831520517393684675456484822377607840070089364395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23292306553515489706057965476726929735339685522092827831520517393684675456484822377607840070089364395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7867497651871126694628452126872913096675443678094867357539037262763554234976397357362608308980837721 : Int) * 23292306553515489706057965476726929735339685522092827831520517393684675456484822377607840070089364395 = (7867497651871126694628452126872913096675443678094867357539037262763554234976397357362608308980837721 : Int) * 23292306553515489706057965476726929735339685522092827831520517393684675456484822377607840070089364395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082F04LogY ^ 2) * q11EdgeS002G021082F04LogH2)) = q11EdgeS002G021082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F04LogY ^ 2) 1 4 q11EdgeS002G021082F04LogH2 q11EdgeS002G021082F04LogH1 q11EdgeS002G021082F04LogH2_exact hBridge32
theorem q11EdgeS002G021082F04LogH0_exact : hsum (q11EdgeS002G021082F04LogY ^ 2) 0 6 = q11EdgeS002G021082F04LogH0 := by
  have hBridge1 : q11EdgeS002G021082F04LogY = N3.frac (-283183734863) (1915839520689) := rfl
  have hInt2 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283183734863 : Int) * (-283183734863 : Int) * (3670441069033857259034721 : Int) = (80193027690957881628769 : Int) * 1915839520689 * 1915839520689 := rfl
  have hBridge6 : (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) = N3.frac (80193027690957881628769) (3670441069033857259034721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F04LogY ^ 2) = (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) := pow_two q11EdgeS002G021082F04LogY
  have hBridge8 : (q11EdgeS002G021082F04LogY ^ 2) = N3.frac (80193027690957881628769) (3670441069033857259034721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F04LogH0 = N3.frac (86123957023604760776059346285148029093189959027528063426199240453995935642541460472169470779713782172611548065677067680154244) (85493038566549713401260398051697136323110723157475855016199896072855857627768425335629317646972115534970853833540466126158795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F04LogH1 = N3.frac (7867497651871126694628452126872913096675443678094867357539037262763554234976397357362608308980837721) (23292306553515489706057965476726929735339685522092827831520517393684675456484822377607840070089364395) := rfl
  have hInt19 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23292306553515489706057965476726929735339685522092827831520517393684675456484822377607840070089364395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85493038566549713401260398051697136323110723157475855016199896072855857627768425335629317646972115534970853833540466126158795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80193027690957881628769 : Int) * (7867497651871126694628452126872913096675443678094867357539037262763554234976397357362608308980837721 : Int) * (85493038566549713401260398051697136323110723157475855016199896072855857627768425335629317646972115534970853833540466126158795 : Int) = (630918457055047374798948233450892770079235870052208409999344381140078014773035136540153132741666637640694232136601553995449 : Int) * 3670441069033857259034721 * 23292306553515489706057965476726929735339685522092827831520517393684675456484822377607840070089364395 := rfl
  have hBridge23 : ((q11EdgeS002G021082F04LogY ^ 2) * q11EdgeS002G021082F04LogH1) = N3.frac (630918457055047374798948233450892770079235870052208409999344381140078014773035136540153132741666637640694232136601553995449) (85493038566549713401260398051697136323110723157475855016199896072855857627768425335629317646972115534970853833540466126158795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85493038566549713401260398051697136323110723157475855016199896072855857627768425335629317646972115534970853833540466126158795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85493038566549713401260398051697136323110723157475855016199896072855857627768425335629317646972115534970853833540466126158795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85493038566549713401260398051697136323110723157475855016199896072855857627768425335629317646972115534970853833540466126158795 + (630918457055047374798948233450892770079235870052208409999344381140078014773035136540153132741666637640694232136601553995449 : Int) * 1) * (85493038566549713401260398051697136323110723157475855016199896072855857627768425335629317646972115534970853833540466126158795 : Int) = (86123957023604760776059346285148029093189959027528063426199240453995935642541460472169470779713782172611548065677067680154244 : Int) * 1 * 85493038566549713401260398051697136323110723157475855016199896072855857627768425335629317646972115534970853833540466126158795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082F04LogY ^ 2) * q11EdgeS002G021082F04LogH1)) = N3.frac (86123957023604760776059346285148029093189959027528063426199240453995935642541460472169470779713782172611548065677067680154244) (85493038566549713401260398051697136323110723157475855016199896072855857627768425335629317646972115534970853833540466126158795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85493038566549713401260398051697136323110723157475855016199896072855857627768425335629317646972115534970853833540466126158795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85493038566549713401260398051697136323110723157475855016199896072855857627768425335629317646972115534970853833540466126158795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86123957023604760776059346285148029093189959027528063426199240453995935642541460472169470779713782172611548065677067680154244 : Int) * 85493038566549713401260398051697136323110723157475855016199896072855857627768425335629317646972115534970853833540466126158795 = (86123957023604760776059346285148029093189959027528063426199240453995935642541460472169470779713782172611548065677067680154244 : Int) * 85493038566549713401260398051697136323110723157475855016199896072855857627768425335629317646972115534970853833540466126158795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082F04LogY ^ 2) * q11EdgeS002G021082F04LogH1)) = q11EdgeS002G021082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F04LogY ^ 2) 0 5 q11EdgeS002G021082F04LogH1 q11EdgeS002G021082F04LogH0 q11EdgeS002G021082F04LogH1_exact hBridge32
theorem q11EdgeS002G021082F04LogP0_exact : (q11EdgeS002G021082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G021082F04LogP0 := by
  have hBridge1 : q11EdgeS002G021082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G021082F04LogP1_exact : (q11EdgeS002G021082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G021082F04LogP1 := by
  have hBridge1 : q11EdgeS002G021082F04LogP1 = N3.frac (80193027690957881628769) (3670441069033857259034721) := rfl
  have hBridge2 : q11EdgeS002G021082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082F04LogY = N3.frac (-283183734863) (1915839520689) := rfl
  have hInt4 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283183734863 : Int) * (-283183734863 : Int) * (3670441069033857259034721 : Int) = (80193027690957881628769 : Int) * 1915839520689 * 1915839520689 := rfl
  have hBridge8 : (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) = N3.frac (80193027690957881628769) (3670441069033857259034721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F04LogY ^ 2) = (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) := pow_two q11EdgeS002G021082F04LogY
  have hBridge10 : (q11EdgeS002G021082F04LogY ^ 2) = N3.frac (80193027690957881628769) (3670441069033857259034721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (80193027690957881628769 : Int) * (3670441069033857259034721 : Int) = (80193027690957881628769 : Int) * 1 * 3670441069033857259034721 := rfl
  have hBridge15 : (q11EdgeS002G021082F04LogP0 * (q11EdgeS002G021082F04LogY ^ 2)) = N3.frac (80193027690957881628769) (3670441069033857259034721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80193027690957881628769 : Int) * 3670441069033857259034721 = (80193027690957881628769 : Int) * 3670441069033857259034721 := rfl
  have hBridge19 : (q11EdgeS002G021082F04LogP0 * (q11EdgeS002G021082F04LogY ^ 2)) = q11EdgeS002G021082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F04LogY ^ 2) 0 q11EdgeS002G021082F04LogP0 q11EdgeS002G021082F04LogP1 q11EdgeS002G021082F04LogP0_exact hBridge19
theorem q11EdgeS002G021082F04LogP2_exact : (q11EdgeS002G021082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G021082F04LogP2 := by
  have hBridge1 : q11EdgeS002G021082F04LogP2 = N3.frac (6430921690242737592060146972441953152328455361) (13472137641250404909090768824702842196780683547841) := rfl
  have hBridge2 : q11EdgeS002G021082F04LogP1 = N3.frac (80193027690957881628769) (3670441069033857259034721) := rfl
  have hBridge3 : q11EdgeS002G021082F04LogY = N3.frac (-283183734863) (1915839520689) := rfl
  have hInt4 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283183734863 : Int) * (-283183734863 : Int) * (3670441069033857259034721 : Int) = (80193027690957881628769 : Int) * 1915839520689 * 1915839520689 := rfl
  have hBridge8 : (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) = N3.frac (80193027690957881628769) (3670441069033857259034721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F04LogY ^ 2) = (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) := pow_two q11EdgeS002G021082F04LogY
  have hBridge10 : (q11EdgeS002G021082F04LogY ^ 2) = N3.frac (80193027690957881628769) (3670441069033857259034721) := hBridge9.trans hBridge8
  have hInt11 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13472137641250404909090768824702842196780683547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80193027690957881628769 : Int) * (80193027690957881628769 : Int) * (13472137641250404909090768824702842196780683547841 : Int) = (6430921690242737592060146972441953152328455361 : Int) * 3670441069033857259034721 * 3670441069033857259034721 := rfl
  have hBridge15 : (q11EdgeS002G021082F04LogP1 * (q11EdgeS002G021082F04LogY ^ 2)) = N3.frac (6430921690242737592060146972441953152328455361) (13472137641250404909090768824702842196780683547841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13472137641250404909090768824702842196780683547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13472137641250404909090768824702842196780683547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6430921690242737592060146972441953152328455361 : Int) * 13472137641250404909090768824702842196780683547841 = (6430921690242737592060146972441953152328455361 : Int) * 13472137641250404909090768824702842196780683547841 := rfl
  have hBridge19 : (q11EdgeS002G021082F04LogP1 * (q11EdgeS002G021082F04LogY ^ 2)) = q11EdgeS002G021082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F04LogY ^ 2) 1 q11EdgeS002G021082F04LogP1 q11EdgeS002G021082F04LogP2 q11EdgeS002G021082F04LogP1_exact hBridge19
theorem q11EdgeS002G021082F04LogP3_exact : (q11EdgeS002G021082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G021082F04LogP3 := by
  have hBridge1 : q11EdgeS002G021082F04LogP3 = N3.frac (515715081184017520284618894286163254726534830982461920876060589880609) (49448687286122404345077199476877986643545630790543272635019713741283587361) := rfl
  have hBridge2 : q11EdgeS002G021082F04LogP2 = N3.frac (6430921690242737592060146972441953152328455361) (13472137641250404909090768824702842196780683547841) := rfl
  have hBridge3 : q11EdgeS002G021082F04LogY = N3.frac (-283183734863) (1915839520689) := rfl
  have hInt4 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283183734863 : Int) * (-283183734863 : Int) * (3670441069033857259034721 : Int) = (80193027690957881628769 : Int) * 1915839520689 * 1915839520689 := rfl
  have hBridge8 : (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) = N3.frac (80193027690957881628769) (3670441069033857259034721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F04LogY ^ 2) = (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) := pow_two q11EdgeS002G021082F04LogY
  have hBridge10 : (q11EdgeS002G021082F04LogY ^ 2) = N3.frac (80193027690957881628769) (3670441069033857259034721) := hBridge9.trans hBridge8
  have hInt11 : (13472137641250404909090768824702842196780683547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49448687286122404345077199476877986643545630790543272635019713741283587361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6430921690242737592060146972441953152328455361 : Int) * (80193027690957881628769 : Int) * (49448687286122404345077199476877986643545630790543272635019713741283587361 : Int) = (515715081184017520284618894286163254726534830982461920876060589880609 : Int) * 13472137641250404909090768824702842196780683547841 * 3670441069033857259034721 := rfl
  have hBridge15 : (q11EdgeS002G021082F04LogP2 * (q11EdgeS002G021082F04LogY ^ 2)) = N3.frac (515715081184017520284618894286163254726534830982461920876060589880609) (49448687286122404345077199476877986643545630790543272635019713741283587361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49448687286122404345077199476877986643545630790543272635019713741283587361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49448687286122404345077199476877986643545630790543272635019713741283587361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (515715081184017520284618894286163254726534830982461920876060589880609 : Int) * 49448687286122404345077199476877986643545630790543272635019713741283587361 = (515715081184017520284618894286163254726534830982461920876060589880609 : Int) * 49448687286122404345077199476877986643545630790543272635019713741283587361 := rfl
  have hBridge19 : (q11EdgeS002G021082F04LogP2 * (q11EdgeS002G021082F04LogY ^ 2)) = q11EdgeS002G021082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F04LogY ^ 2) 2 q11EdgeS002G021082F04LogP2 q11EdgeS002G021082F04LogP3 q11EdgeS002G021082F04LogP2_exact hBridge19
theorem q11EdgeS002G021082F04LogP4_exact : (q11EdgeS002G021082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G021082F04LogP4 := by
  have hBridge1 : q11EdgeS002G021082F04LogP4 = N3.frac (41356753786034508991574863437928735913062792964743330146769406691655692652278378668169640321) (181498492624796023683568562156313738197452094977346710375484551119620847712868745799541610935761281) := rfl
  have hBridge2 : q11EdgeS002G021082F04LogP3 = N3.frac (515715081184017520284618894286163254726534830982461920876060589880609) (49448687286122404345077199476877986643545630790543272635019713741283587361) := rfl
  have hBridge3 : q11EdgeS002G021082F04LogY = N3.frac (-283183734863) (1915839520689) := rfl
  have hInt4 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283183734863 : Int) * (-283183734863 : Int) * (3670441069033857259034721 : Int) = (80193027690957881628769 : Int) * 1915839520689 * 1915839520689 := rfl
  have hBridge8 : (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) = N3.frac (80193027690957881628769) (3670441069033857259034721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F04LogY ^ 2) = (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) := pow_two q11EdgeS002G021082F04LogY
  have hBridge10 : (q11EdgeS002G021082F04LogY ^ 2) = N3.frac (80193027690957881628769) (3670441069033857259034721) := hBridge9.trans hBridge8
  have hInt11 : (49448687286122404345077199476877986643545630790543272635019713741283587361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181498492624796023683568562156313738197452094977346710375484551119620847712868745799541610935761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (515715081184017520284618894286163254726534830982461920876060589880609 : Int) * (80193027690957881628769 : Int) * (181498492624796023683568562156313738197452094977346710375484551119620847712868745799541610935761281 : Int) = (41356753786034508991574863437928735913062792964743330146769406691655692652278378668169640321 : Int) * 49448687286122404345077199476877986643545630790543272635019713741283587361 * 3670441069033857259034721 := rfl
  have hBridge15 : (q11EdgeS002G021082F04LogP3 * (q11EdgeS002G021082F04LogY ^ 2)) = N3.frac (41356753786034508991574863437928735913062792964743330146769406691655692652278378668169640321) (181498492624796023683568562156313738197452094977346710375484551119620847712868745799541610935761281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181498492624796023683568562156313738197452094977346710375484551119620847712868745799541610935761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181498492624796023683568562156313738197452094977346710375484551119620847712868745799541610935761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41356753786034508991574863437928735913062792964743330146769406691655692652278378668169640321 : Int) * 181498492624796023683568562156313738197452094977346710375484551119620847712868745799541610935761281 = (41356753786034508991574863437928735913062792964743330146769406691655692652278378668169640321 : Int) * 181498492624796023683568562156313738197452094977346710375484551119620847712868745799541610935761281 := rfl
  have hBridge19 : (q11EdgeS002G021082F04LogP3 * (q11EdgeS002G021082F04LogY ^ 2)) = q11EdgeS002G021082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F04LogY ^ 2) 3 q11EdgeS002G021082F04LogP3 q11EdgeS002G021082F04LogP4 q11EdgeS002G021082F04LogP3_exact hBridge19
theorem q11EdgeS002G021082F04LogP5_exact : (q11EdgeS002G021082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G021082F04LogP5 := by
  have hBridge1 : q11EdgeS002G021082F04LogP5 = N3.frac (3316523301571592589534082243184278621211263913418552920711131370341832831915552484763948566796762368536676375994849) (666179521297789974555275828974263399920343297330980688437921268100175513982611106511397280366016484688084575326289346437601) := rfl
  have hBridge2 : q11EdgeS002G021082F04LogP4 = N3.frac (41356753786034508991574863437928735913062792964743330146769406691655692652278378668169640321) (181498492624796023683568562156313738197452094977346710375484551119620847712868745799541610935761281) := rfl
  have hBridge3 : q11EdgeS002G021082F04LogY = N3.frac (-283183734863) (1915839520689) := rfl
  have hInt4 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283183734863 : Int) * (-283183734863 : Int) * (3670441069033857259034721 : Int) = (80193027690957881628769 : Int) * 1915839520689 * 1915839520689 := rfl
  have hBridge8 : (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) = N3.frac (80193027690957881628769) (3670441069033857259034721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F04LogY ^ 2) = (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) := pow_two q11EdgeS002G021082F04LogY
  have hBridge10 : (q11EdgeS002G021082F04LogY ^ 2) = N3.frac (80193027690957881628769) (3670441069033857259034721) := hBridge9.trans hBridge8
  have hInt11 : (181498492624796023683568562156313738197452094977346710375484551119620847712868745799541610935761281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (666179521297789974555275828974263399920343297330980688437921268100175513982611106511397280366016484688084575326289346437601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41356753786034508991574863437928735913062792964743330146769406691655692652278378668169640321 : Int) * (80193027690957881628769 : Int) * (666179521297789974555275828974263399920343297330980688437921268100175513982611106511397280366016484688084575326289346437601 : Int) = (3316523301571592589534082243184278621211263913418552920711131370341832831915552484763948566796762368536676375994849 : Int) * 181498492624796023683568562156313738197452094977346710375484551119620847712868745799541610935761281 * 3670441069033857259034721 := rfl
  have hBridge15 : (q11EdgeS002G021082F04LogP4 * (q11EdgeS002G021082F04LogY ^ 2)) = N3.frac (3316523301571592589534082243184278621211263913418552920711131370341832831915552484763948566796762368536676375994849) (666179521297789974555275828974263399920343297330980688437921268100175513982611106511397280366016484688084575326289346437601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (666179521297789974555275828974263399920343297330980688437921268100175513982611106511397280366016484688084575326289346437601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (666179521297789974555275828974263399920343297330980688437921268100175513982611106511397280366016484688084575326289346437601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3316523301571592589534082243184278621211263913418552920711131370341832831915552484763948566796762368536676375994849 : Int) * 666179521297789974555275828974263399920343297330980688437921268100175513982611106511397280366016484688084575326289346437601 = (3316523301571592589534082243184278621211263913418552920711131370341832831915552484763948566796762368536676375994849 : Int) * 666179521297789974555275828974263399920343297330980688437921268100175513982611106511397280366016484688084575326289346437601 := rfl
  have hBridge19 : (q11EdgeS002G021082F04LogP4 * (q11EdgeS002G021082F04LogY ^ 2)) = q11EdgeS002G021082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F04LogY ^ 2) 4 q11EdgeS002G021082F04LogP4 q11EdgeS002G021082F04LogP5 q11EdgeS002G021082F04LogP4_exact hBridge19
theorem q11EdgeS002G021082F04LogP6_exact : (q11EdgeS002G021082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G021082F04LogP6 := by
  have hBridge1 : q11EdgeS002G021082F04LogP6 = N3.frac (265962044960637781791865200013538366405408866303371927999352608939564045685926781925655619751236775332066699331293534960520600212874210881) (2445172674320723514160355123745258476355754439425648646783722940942513798908888701867039474180757461732585340114978964587321728686651676793318944321) := rfl
  have hBridge2 : q11EdgeS002G021082F04LogP5 = N3.frac (3316523301571592589534082243184278621211263913418552920711131370341832831915552484763948566796762368536676375994849) (666179521297789974555275828974263399920343297330980688437921268100175513982611106511397280366016484688084575326289346437601) := rfl
  have hBridge3 : q11EdgeS002G021082F04LogY = N3.frac (-283183734863) (1915839520689) := rfl
  have hInt4 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283183734863 : Int) * (-283183734863 : Int) * (3670441069033857259034721 : Int) = (80193027690957881628769 : Int) * 1915839520689 * 1915839520689 := rfl
  have hBridge8 : (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) = N3.frac (80193027690957881628769) (3670441069033857259034721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F04LogY ^ 2) = (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) := pow_two q11EdgeS002G021082F04LogY
  have hBridge10 : (q11EdgeS002G021082F04LogY ^ 2) = N3.frac (80193027690957881628769) (3670441069033857259034721) := hBridge9.trans hBridge8
  have hInt11 : (666179521297789974555275828974263399920343297330980688437921268100175513982611106511397280366016484688084575326289346437601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2445172674320723514160355123745258476355754439425648646783722940942513798908888701867039474180757461732585340114978964587321728686651676793318944321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3316523301571592589534082243184278621211263913418552920711131370341832831915552484763948566796762368536676375994849 : Int) * (80193027690957881628769 : Int) * (2445172674320723514160355123745258476355754439425648646783722940942513798908888701867039474180757461732585340114978964587321728686651676793318944321 : Int) = (265962044960637781791865200013538366405408866303371927999352608939564045685926781925655619751236775332066699331293534960520600212874210881 : Int) * 666179521297789974555275828974263399920343297330980688437921268100175513982611106511397280366016484688084575326289346437601 * 3670441069033857259034721 := rfl
  have hBridge15 : (q11EdgeS002G021082F04LogP5 * (q11EdgeS002G021082F04LogY ^ 2)) = N3.frac (265962044960637781791865200013538366405408866303371927999352608939564045685926781925655619751236775332066699331293534960520600212874210881) (2445172674320723514160355123745258476355754439425648646783722940942513798908888701867039474180757461732585340114978964587321728686651676793318944321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2445172674320723514160355123745258476355754439425648646783722940942513798908888701867039474180757461732585340114978964587321728686651676793318944321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2445172674320723514160355123745258476355754439425648646783722940942513798908888701867039474180757461732585340114978964587321728686651676793318944321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (265962044960637781791865200013538366405408866303371927999352608939564045685926781925655619751236775332066699331293534960520600212874210881 : Int) * 2445172674320723514160355123745258476355754439425648646783722940942513798908888701867039474180757461732585340114978964587321728686651676793318944321 = (265962044960637781791865200013538366405408866303371927999352608939564045685926781925655619751236775332066699331293534960520600212874210881 : Int) * 2445172674320723514160355123745258476355754439425648646783722940942513798908888701867039474180757461732585340114978964587321728686651676793318944321 := rfl
  have hBridge19 : (q11EdgeS002G021082F04LogP5 * (q11EdgeS002G021082F04LogY ^ 2)) = q11EdgeS002G021082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F04LogY ^ 2) 5 q11EdgeS002G021082F04LogP5 q11EdgeS002G021082F04LogP6 q11EdgeS002G021082F04LogP5_exact hBridge19
def q11EdgeS002G021082F04LogPositive : QI := ⟨((4245299938695 : Rat) / 1099511627776), ((2122649969385 : Rat) / 549755813888)⟩
theorem q11EdgeS002G021082F04LogPositive_exact : logPos q11EdgeS002G021082F04LogArgument q11EdgeS002G021082F04LogK = q11EdgeS002G021082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G021082F04LogArgument q11EdgeS002G021082F04LogK q11EdgeS002G021082F04LogDown q11EdgeS002G021082F04LogUp q11EdgeS002G021082F04LogY q11EdgeS002G021082F04LogH0 q11EdgeS002G021082F04LogP6 q11EdgeS002G021082F04LogPositive
    q11EdgeS002G021082F04LogDown_exact q11EdgeS002G021082F04LogUp_exact q11EdgeS002G021082F04LogY_exact q11EdgeS002G021082F04LogH0_exact q11EdgeS002G021082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F04LogDown = N3.frac (816327892913) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G021082F04LogUp = N3.frac (408163946457) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G021082F04LogY = N3.frac (-283183734863) (1915839520689) := rfl
  have hBridge7 : q11EdgeS002G021082F04LogH0 = N3.frac (86123957023604760776059346285148029093189959027528063426199240453995935642541460472169470779713782172611548065677067680154244) (85493038566549713401260398051697136323110723157475855016199896072855857627768425335629317646972115534970853833540466126158795) := rfl
  have hBridge8 : q11EdgeS002G021082F04LogP6 = N3.frac (265962044960637781791865200013538366405408866303371927999352608939564045685926781925655619751236775332066699331293534960520600212874210881) (2445172674320723514160355123745258476355754439425648646783722940942513798908888701867039474180757461732585340114978964587321728686651676793318944321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (816327892913 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 816327892912 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G021082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1915839520689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1915839520688 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-283183734863 : Int) * 1 < (0 : Int) * 1915839520689 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283183734862 rfl
  have hBridge16 : q11EdgeS002G021082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G021082F04LogY) = N3.frac (283183734863) (1915839520689) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-283183734863) (1915839520689))
  have hInt18 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (85493038566549713401260398051697136323110723157475855016199896072855857627768425335629317646972115534970853833540466126158795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (163790942029584794551161040931840791096262339687494714741326865222431779700969884571700355874951187138666891426035244815025706417501809755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-283183734863 : Int) * (86123957023604760776059346285148029093189959027528063426199240453995935642541460472169470779713782172611548065677067680154244 : Int) * (163790942029584794551161040931840791096262339687494714741326865222431779700969884571700355874951187138666891426035244815025706417501809755 : Int) = (-24388903811124897208112132036366463465432915676145340431576653076536368787877072485835634203685493569795764727722675244516105919840208572 : Int) * 1915839520689 * 85493038566549713401260398051697136323110723157475855016199896072855857627768425335629317646972115534970853833540466126158795 := rfl
  have hBridge22 : (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogH0) = N3.frac (-24388903811124897208112132036366463465432915676145340431576653076536368787877072485835634203685493569795764727722675244516105919840208572) (163790942029584794551161040931840791096262339687494714741326865222431779700969884571700355874951187138666891426035244815025706417501809755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (163790942029584794551161040931840791096262339687494714741326865222431779700969884571700355874951187138666891426035244815025706417501809755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (163790942029584794551161040931840791096262339687494714741326865222431779700969884571700355874951187138666891426035244815025706417501809755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-24388903811124897208112132036366463465432915676145340431576653076536368787877072485835634203685493569795764727722675244516105919840208572 : Int) * (163790942029584794551161040931840791096262339687494714741326865222431779700969884571700355874951187138666891426035244815025706417501809755 : Int) = (-48777807622249794416224264072732926930865831352290680863153306153072737575754144971671268407370987139591529455445350489032211839680417144 : Int) * 1 * 163790942029584794551161040931840791096262339687494714741326865222431779700969884571700355874951187138666891426035244815025706417501809755 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogH0)) = N3.frac (-48777807622249794416224264072732926930865831352290680863153306153072737575754144971671268407370987139591529455445350489032211839680417144) (163790942029584794551161040931840791096262339687494714741326865222431779700969884571700355874951187138666891426035244815025706417501809755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2445172674320723514160355123745258476355754439425648646783722940942513798908888701867039474180757461732585340114978964587321728686651676793318944321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4684558444372455236028666464562141281877823024676218587907049220622279090404373861766596325621904966432716557498669343664291965373269649940010310805448118557169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283183734863 : Int) * (265962044960637781791865200013538366405408866303371927999352608939564045685926781925655619751236775332066699331293534960520600212874210881 : Int) * (4684558444372455236028666464562141281877823024676218587907049220622279090404373861766596325621904966432716557498669343664291965373269649940010310805448118557169 : Int) = (75316125223754534870328003850870312762627450764363490981445795245588828304331108783265681601080181001971074965264567803086086823132191893295453644303 : Int) * 1915839520689 * 2445172674320723514160355123745258476355754439425648646783722940942513798908888701867039474180757461732585340114978964587321728686651676793318944321 := rfl
  have hBridge32 : ((-q11EdgeS002G021082F04LogY) * q11EdgeS002G021082F04LogP6) = N3.frac (75316125223754534870328003850870312762627450764363490981445795245588828304331108783265681601080181001971074965264567803086086823132191893295453644303) (4684558444372455236028666464562141281877823024676218587907049220622279090404373861766596325621904966432716557498669343664291965373269649940010310805448118557169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1915839520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-283183734863 : Int) * (-283183734863 : Int) * (3670441069033857259034721 : Int) = (80193027690957881628769 : Int) * 1915839520689 * 1915839520689 := rfl
  have hBridge37 : (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) = N3.frac (80193027690957881628769) (3670441069033857259034721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G021082F04LogY ^ 2) = (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogY) := pow_two q11EdgeS002G021082F04LogY
  have hBridge39 : (q11EdgeS002G021082F04LogY ^ 2) = N3.frac (80193027690957881628769) (3670441069033857259034721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3670441069033857259034721 - (80193027690957881628769 : Int) * 1) * (3670441069033857259034721 : Int) = (3590248041342899377405952 : Int) * 1 * 3670441069033857259034721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G021082F04LogY ^ 2)) = N3.frac (3590248041342899377405952) (3670441069033857259034721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4684558444372455236028666464562141281877823024676218587907049220622279090404373861766596325621904966432716557498669343664291965373269649940010310805448118557169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3670441069033857259034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4582208640089027413460044703377576650678535644962825360512338711443519057176804996042470952734642319769401224446417205942324769600314196827576841464621173833728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3590248041342899377405952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (75316125223754534870328003850870312762627450764363490981445795245588828304331108783265681601080181001971074965264567803086086823132191893295453644303 : Int) * 3670441069033857259034721 * (4582208640089027413460044703377576650678535644962825360512338711443519057176804996042470952734642319769401224446417205942324769600314196827576841464621173833728 : Int) = (75316125223754534870328003850870312762627450764363490981445795245588828304331108783265681601080181001971074965264567803086086823132191893295453644303 : Int) * 4684558444372455236028666464562141281877823024676218587907049220622279090404373861766596325621904966432716557498669343664291965373269649940010310805448118557169 * (3590248041342899377405952 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G021082F04LogY) * q11EdgeS002G021082F04LogP6) / ((1 : Rat) - (q11EdgeS002G021082F04LogY ^ 2))) = N3.frac (75316125223754534870328003850870312762627450764363490981445795245588828304331108783265681601080181001971074965264567803086086823132191893295453644303) (4582208640089027413460044703377576650678535644962825360512338711443519057176804996042470952734642319769401224446417205942324769600314196827576841464621173833728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4582208640089027413460044703377576650678535644962825360512338711443519057176804996042470952734642319769401224446417205942324769600314196827576841464621173833728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2291104320044513706730022351688788325339267822481412680256169355721759528588402498021235476367321159884700612223208602971162384800157098413788420732310586916864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (75316125223754534870328003850870312762627450764363490981445795245588828304331108783265681601080181001971074965264567803086086823132191893295453644303 : Int) * (2291104320044513706730022351688788325339267822481412680256169355721759528588402498021235476367321159884700612223208602971162384800157098413788420732310586916864 : Int) = (75316125223754534870328003850870312762627450764363490981445795245588828304331108783265681601080181001971074965264567803086086823132191893295453644303 : Int) * 1 * 4582208640089027413460044703377576650678535644962825360512338711443519057176804996042470952734642319769401224446417205942324769600314196827576841464621173833728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G021082F04LogY) * q11EdgeS002G021082F04LogP6) / ((1 : Rat) - (q11EdgeS002G021082F04LogY ^ 2)))) = N3.frac (75316125223754534870328003850870312762627450764363490981445795245588828304331108783265681601080181001971074965264567803086086823132191893295453644303) (2291104320044513706730022351688788325339267822481412680256169355721759528588402498021235476367321159884700612223208602971162384800157098413788420732310586916864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G021082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G021082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G021082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G021082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((408163946457 : Int) * 1099511627776 - (816327892913 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G021082F04LogUp - q11EdgeS002G021082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (816327892913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (816327892913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (816327892913 : Int) = (1 : Int) * 1099511627776 * (816327892913 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G021082F04LogUp - q11EdgeS002G021082F04LogDown) / q11EdgeS002G021082F04LogDown) = N3.frac (1) (816327892913) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (163790942029584794551161040931840791096262339687494714741326865222431779700969884571700355874951187138666891426035244815025706417501809755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2291104320044513706730022351688788325339267822481412680256169355721759528588402498021235476367321159884700612223208602971162384800157098413788420732310586916864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (882075163217137777091058605400183505255618111655343881898625201952877418506534961738175658401418646555609735705935312143897518148060482889308541981939575962992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-48777807622249794416224264072732926930865831352290680863153306153072737575754144971671268407370987139591529455445350489032211839680417144 : Int) * 2291104320044513706730022351688788325339267822481412680256169355721759528588402498021235476367321159884700612223208602971162384800157098413788420732310586916864 - (75316125223754534870328003850870312762627450764363490981445795245588828304331108783265681601080181001971074965264567803086086823132191893295453644303 : Int) * 163790942029584794551161040931840791096262339687494714741326865222431779700969884571700355874951187138666891426035244815025706417501809755) * (882075163217137777091058605400183505255618111655343881898625201952877418506534961738175658401418646555609735705935312143897518148060482889308541981939575962992640 : Int) = (-262686642444171316631743481586123781205708874254460304483608045715979890607045889955220790595340063091488675612993585109397525177751691544592181302698245635718287 : Int) * 163790942029584794551161040931840791096262339687494714741326865222431779700969884571700355874951187138666891426035244815025706417501809755 * 2291104320044513706730022351688788325339267822481412680256169355721759528588402498021235476367321159884700612223208602971162384800157098413788420732310586916864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082F04LogY) * q11EdgeS002G021082F04LogP6) / ((1 : Rat) - (q11EdgeS002G021082F04LogY ^ 2))))) = N3.frac (-262686642444171316631743481586123781205708874254460304483608045715979890607045889955220790595340063091488675612993585109397525177751691544592181302698245635718287) (882075163217137777091058605400183505255618111655343881898625201952877418506534961738175658401418646555609735705935312143897518148060482889308541981939575962992640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G021082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (882075163217137777091058605400183505255618111655343881898625201952877418506534961738175658401418646555609735705935312143897518148060482889308541981939575962992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (84121242830003526410203800716417646909295855680021656217443962283408872461942192243402067031995644240914319582551509107961417975240753449374059866136510464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-262686642444171316631743481586123781205708874254460304483608045715979890607045889955220790595340063091488675612993585109397525177751691544592181302698245635718287 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 882075163217137777091058605400183505255618111655343881898625201952877418506534961738175658401418646555609735705935312143897518148060482889308541981939575962992640) * (84121242830003526410203800716417646909295855680021656217443962283408872461942192243402067031995644240914319582551509107961417975240753449374059866136510464000000000000000000000 : Int) = (324798663340692944690809031505902322540883057117855122831034401513577130064045866432267081481957048909494141685647789829456485366155340779009554510571075117749810351458104827553 : Int) * 882075163217137777091058605400183505255618111655343881898625201952877418506534961738175658401418646555609735705935312143897518148060482889308541981939575962992640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082F04LogY) * q11EdgeS002G021082F04LogP6) / ((1 : Rat) - (q11EdgeS002G021082F04LogY ^ 2))))) + ((q11EdgeS002G021082F04LogK : Rat) * L2.lo)) = N3.frac (324798663340692944690809031505902322540883057117855122831034401513577130064045866432267081481957048909494141685647789829456485366155340779009554510571075117749810351458104827553) (84121242830003526410203800716417646909295855680021656217443962283408872461942192243402067031995644240914319582551509107961417975240753449374059866136510464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (163790942029584794551161040931840791096262339687494714741326865222431779700969884571700355874951187138666891426035244815025706417501809755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2291104320044513706730022351688788325339267822481412680256169355721759528588402498021235476367321159884700612223208602971162384800157098413788420732310586916864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (882075163217137777091058605400183505255618111655343881898625201952877418506534961738175658401418646555609735705935312143897518148060482889308541981939575962992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-48777807622249794416224264072732926930865831352290680863153306153072737575754144971671268407370987139591529455445350489032211839680417144 : Int) * 2291104320044513706730022351688788325339267822481412680256169355721759528588402498021235476367321159884700612223208602971162384800157098413788420732310586916864 + (75316125223754534870328003850870312762627450764363490981445795245588828304331108783265681601080181001971074965264567803086086823132191893295453644303 : Int) * 163790942029584794551161040931840791096262339687494714741326865222431779700969884571700355874951187138666891426035244815025706417501809755) * (882075163217137777091058605400183505255618111655343881898625201952877418506534961738175658401418646555609735705935312143897518148060482889308541981939575962992640 : Int) = (-262686642386177900209452489735971218240538733427237167395048157660266628267942492160885836832225488258656936241475857386143807969375404690780393544860746329604977 : Int) * 163790942029584794551161040931840791096262339687494714741326865222431779700969884571700355874951187138666891426035244815025706417501809755 * 2291104320044513706730022351688788325339267822481412680256169355721759528588402498021235476367321159884700612223208602971162384800157098413788420732310586916864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082F04LogY) * q11EdgeS002G021082F04LogP6) / ((1 : Rat) - (q11EdgeS002G021082F04LogY ^ 2))))) = N3.frac (-262686642386177900209452489735971218240538733427237167395048157660266628267942492160885836832225488258656936241475857386143807969375404690780393544860746329604977) (882075163217137777091058605400183505255618111655343881898625201952877418506534961738175658401418646555609735705935312143897518148060482889308541981939575962992640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (882075163217137777091058605400183505255618111655343881898625201952877418506534961738175658401418646555609735705935312143897518148060482889308541981939575962992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (816327892913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (882075163217137777091058605400183505255618111655343881898625201952877418506534961738175658401418646555609735705935312143897518148060482889308541981939575962992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-262686642386177900209452489735971218240538733427237167395048157660266628267942492160885836832225488258656936241475857386143807969375404690780393544860746329604977 : Int) * 816327892913 + (1 : Int) * 882075163217137777091058605400183505255618111655343881898625201952877418506534961738175658401418646555609735705935312143897518148060482889308541981939575962992640) * (882075163217137777091058605400183505255618111655343881898625201952877418506534961738175658401418646555609735705935312143897518148060482889308541981939575962992640 : Int) = (-262686642385097359937737010352333024571984636434719205559332216294526829761789720178437080638357177737423819854623582008408940749780311219862043319065870775075697 : Int) * 882075163217137777091058605400183505255618111655343881898625201952877418506534961738175658401418646555609735705935312143897518148060482889308541981939575962992640 * 816327892913 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082F04LogY) * q11EdgeS002G021082F04LogP6) / ((1 : Rat) - (q11EdgeS002G021082F04LogY ^ 2))))) + ((q11EdgeS002G021082F04LogUp - q11EdgeS002G021082F04LogDown) / q11EdgeS002G021082F04LogDown)) = N3.frac (-262686642385097359937737010352333024571984636434719205559332216294526829761789720178437080638357177737423819854623582008408940749780311219862043319065870775075697) (882075163217137777091058605400183505255618111655343881898625201952877418506534961738175658401418646555609735705935312143897518148060482889308541981939575962992640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G021082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (882075163217137777091058605400183505255618111655343881898625201952877418506534961738175658401418646555609735705935312143897518148060482889308541981939575962992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (84121242830003526410203800716417646909295855680021656217443962283408872461942192243402067031995644240914319582551509107961417975240753449374059866136510464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-262686642385097359937737010352333024571984636434719205559332216294526829761789720178437080638357177737423819854623582008408940749780311219862043319065870775075697 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 882075163217137777091058605400183505255618111655343881898625201952877418506534961738175658401418646555609735705935312143897518148060482889308541981939575962992640) * (84121242830003526410203800716417646909295855680021656217443962283408872461942192243402067031995644240914319582551509107961417975240753449374059866136510464000000000000000000000 : Int) = (324798663346326676218070662728922264185195971913934968255286867533339657924367666758471474341227344541331405718848865858311069377443696815919947566727303923099011673240373109087 : Int) * 882075163217137777091058605400183505255618111655343881898625201952877418506534961738175658401418646555609735705935312143897518148060482889308541981939575962992640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082F04LogY) * q11EdgeS002G021082F04LogP6) / ((1 : Rat) - (q11EdgeS002G021082F04LogY ^ 2))))) + ((q11EdgeS002G021082F04LogUp - q11EdgeS002G021082F04LogDown) / q11EdgeS002G021082F04LogDown)) + ((q11EdgeS002G021082F04LogK : Rat) * L2.hi)) = N3.frac (324798663346326676218070662728922264185195971913934968255286867533339657924367666758471474341227344541331405718848865858311069377443696815919947566727303923099011673240373109087) (84121242830003526410203800716417646909295855680021656217443962283408872461942192243402067031995644240914319582551509107961417975240753449374059866136510464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (84121242830003526410203800716417646909295855680021656217443962283408872461942192243402067031995644240914319582551509107961417975240753449374059866136510464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4245299938695 : Int) * 84121242830003526410203800716417646909295855680021656217443962283408872461942192243402067031995644240914319582551509107961417975240753449374059866136510464000000000000000000000 ≤ (324798663340692944690809031505902322540883057117855122831034401513577130064045866432267081481957048909494141685647789829456485366155340779009554510571075117749810351458104827553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33138700918166653552897704535454096098564501503837546693569962943275281717556721040032121134558690969018284694095791586540472311481037142018022739038845366995494010842804912128 rfl
  have hInt115 : (324798663340692944690809031505902322540883057117855122831034401513577130064045866432267081481957048909494141685647789829456485366155340779009554510571075117749810351458104827553 : Int) * 1099511627776 < ((4245299938695 : Int)+1) * 84121242830003526410203800716417646909295855680021656217443962283408872461942192243402067031995644240914319582551509107961417975240753449374059866136510464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50982541911836872857306096180963550810731354176184109523873999340133590744385471203369945897436953271896034888455717521420945663759716307356037127097665097004505989157195087871 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082F04LogY) * q11EdgeS002G021082F04LogP6) / ((1 : Rat) - (q11EdgeS002G021082F04LogY ^ 2))))) + ((q11EdgeS002G021082F04LogK : Rat) * L2.lo))) = N3.frac (4245299938695) 1099511627776 := root129_rdn_cert (4245299938695 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (84121242830003526410203800716417646909295855680021656217443962283408872461942192243402067031995644240914319582551509107961417975240753449374059866136510464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4245299938770 : Int)-1) * 84121242830003526410203800716417646909295855680021656217443962283408872461942192243402067031995644240914319582551509107961417975240753449374059866136510464000000000000000000000 < (324798663346326676218070662728922264185195971913934968255286867533339657924367666758471474341227344541331405718848865858311069377443696815919947566727303923099011673240373109087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2520053490312365049498171367571185347617127268529207973941546641991759377674275406352802493013603820572647985921728648399447202047888914640104175937272445348057693825387200511 rfl
  have hInt119 : (324798663346326676218070662728922264185195971913934968255286867533339657924367666758471474341227344541331405718848865858311069377443696815919947566727303923099011673240373109087 : Int) * 1099511627776 ≤ (4245299938770 : Int) * 84121242830003526410203800716417646909295855680021656217443962283408872461942192243402067031995644240914319582551509107961417975240753449374059866136510464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81601189339691161360705629348846461561678728411492448243502415641417113084267916837049264538982040420341671596629780459561970773192864534733955690199238018651942306174612799488 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082F04LogY) * q11EdgeS002G021082F04LogP6) / ((1 : Rat) - (q11EdgeS002G021082F04LogY ^ 2))))) + ((q11EdgeS002G021082F04LogUp - q11EdgeS002G021082F04LogDown) / q11EdgeS002G021082F04LogDown)) + ((q11EdgeS002G021082F04LogK : Rat) * L2.hi))) = N3.frac (4245299938770) 1099511627776 := root129_rup_cert (4245299938770 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G021082F04LogPositive.lo = N3.frac (4245299938695) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G021082F04LogPositive.hi = N3.frac (2122649969385) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4245299938695 : Int) * 1099511627776 = (4245299938695 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082F04LogY) * q11EdgeS002G021082F04LogP6) / ((1 : Rat) - (q11EdgeS002G021082F04LogY ^ 2))))) + ((q11EdgeS002G021082F04LogK : Rat) * L2.lo))) = q11EdgeS002G021082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4245299938770 : Int) * 549755813888 = (2122649969385 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G021082F04LogY * q11EdgeS002G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082F04LogY) * q11EdgeS002G021082F04LogP6) / ((1 : Rat) - (q11EdgeS002G021082F04LogY ^ 2))))) + ((q11EdgeS002G021082F04LogUp - q11EdgeS002G021082F04LogDown) / q11EdgeS002G021082F04LogDown)) + ((q11EdgeS002G021082F04LogK : Rat) * L2.hi))) = q11EdgeS002G021082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G021082F04LogValue : QI := ⟨((4245299938695 : Rat) / 1099511627776), ((2122649969385 : Rat) / 549755813888)⟩
theorem q11EdgeS002G021082F04LogValue_exact : logI q11EdgeS002G021082F04LogArgument = q11EdgeS002G021082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G021082F04LogArgument q11EdgeS002G021082F04LogK q11EdgeS002G021082F04LogPositive q11EdgeS002G021082F04LogValue q11EdgeS002G021082F04LogK_exact q11EdgeS002G021082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F04LogArgument = N3.frac (1202414607229409990217975373073020966237609241) (25305181700208447147234873291750756025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25305181700208447147234873291750756025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25305181700208447147234873291750756024999999 rfl
  have hInt7 : (0 : Int) * 25305181700208447147234873291750756025000000 < (1202414607229409990217975373073020966237609241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1202414607229409990217975373073020966237609240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G021082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082F04LogPositive.lo = N3.frac (4245299938695) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G021082F04LogPositive.hi = N3.frac (2122649969385) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G021082F04LogValue.lo = N3.frac (4245299938695) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G021082F04LogValue.hi = N3.frac (2122649969385) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4245299938695 : Int) * 1099511627776 = (4245299938695 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G021082F04LogPositive.lo = q11EdgeS002G021082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2122649969385 : Int) * 549755813888 = (2122649969385 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G021082F04LogPositive.hi = q11EdgeS002G021082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G021082F04AtanMagnitude : Rat := ((34664345267561664396421 : Rat) / 893182176650000000000)
def q11EdgeS002G021082F04AtanReduced : Rat := ((893182176650000000000 : Rat) / 34664345267561664396421)
def q11EdgeS002G021082F04AtanRatio : Rat := ((893182176650000000000 : Rat) / 34664345267561664396421)
def q11EdgeS002G021082F04AtanDown : Rat := ((3541333975 : Rat) / 137438953472)
def q11EdgeS002G021082F04AtanUp : Rat := ((28330671801 : Rat) / 1099511627776)
def q11EdgeS002G021082F04AtanIndex : Nat := 0
theorem q11EdgeS002G021082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G021082F04AtanArgument = q11EdgeS002G021082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G021082F04AtanArgument = N3.frac (34664345267561664396421) (893182176650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (0 : Int) * 893182176650000000000 ≤ (34664345267561664396421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34664345267561664396421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G021082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G021082F04AtanMagnitude = N3.frac (34664345267561664396421) (893182176650000000000) := rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34664345267561664396421 : Int) * 893182176650000000000 = (34664345267561664396421 : Int) * 893182176650000000000 := rfl
  have hBridge11 : q11EdgeS002G021082F04AtanArgument = q11EdgeS002G021082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G021082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G021082F04AtanMagnitude = q11EdgeS002G021082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G021082F04AtanMagnitude = N3.frac (34664345267561664396421) (893182176650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (1 : Int) * 893182176650000000000 < (34664345267561664396421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33771163090911664396420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G021082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34664345267561664396421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34664345267561664396421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 893182176650000000000 * (34664345267561664396421 : Int) = (893182176650000000000 : Int) * 1 * (34664345267561664396421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G021082F04AtanMagnitude) = N3.frac (893182176650000000000) (34664345267561664396421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G021082F04AtanReduced = N3.frac (893182176650000000000) (34664345267561664396421) := rfl
  have hInt14 : (34664345267561664396421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34664345267561664396421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (893182176650000000000 : Int) * 34664345267561664396421 = (893182176650000000000 : Int) * 34664345267561664396421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G021082F04AtanMagnitude) = q11EdgeS002G021082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G021082F04AtanIndex_exact : atIdx q11EdgeS002G021082F04AtanReduced = q11EdgeS002G021082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G021082F04AtanReduced = N3.frac (893182176650000000000) (34664345267561664396421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34664345267561664396421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34664345267561664396420 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (893182176650000000000 : Int) * 8 < (1 : Int) * 34664345267561664396421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27518887854361664396420 rfl
  have hBridge13 : q11EdgeS002G021082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G021082F04AtanIndex]
theorem q11EdgeS002G021082F04AtanRatio_exact : (q11EdgeS002G021082F04AtanReduced - (q11EdgeS002G021082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G021082F04AtanReduced * ((q11EdgeS002G021082F04AtanIndex : Rat) / 4)) = q11EdgeS002G021082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G021082F04AtanReduced = N3.frac (893182176650000000000) (34664345267561664396421) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G021082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G021082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G021082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G021082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34664345267561664396421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34664345267561664396421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((893182176650000000000 : Int) * 1 - (0 : Int) * 34664345267561664396421) * (34664345267561664396421 : Int) = (893182176650000000000 : Int) * 34664345267561664396421 * 1 := rfl
  have hBridge16 : (q11EdgeS002G021082F04AtanReduced - ((q11EdgeS002G021082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (893182176650000000000) (34664345267561664396421) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34664345267561664396421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (893182176650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34664345267561664396421 * 1 := rfl
  have hBridge22 : (q11EdgeS002G021082F04AtanReduced * ((q11EdgeS002G021082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G021082F04AtanReduced * ((q11EdgeS002G021082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34664345267561664396421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34664345267561664396421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (893182176650000000000 : Int) * 1 * (34664345267561664396421 : Int) = (893182176650000000000 : Int) * 34664345267561664396421 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082F04AtanReduced - ((q11EdgeS002G021082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082F04AtanReduced * ((q11EdgeS002G021082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (893182176650000000000) (34664345267561664396421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G021082F04AtanRatio = N3.frac (893182176650000000000) (34664345267561664396421) := rfl
  have hInt35 : (34664345267561664396421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34664345267561664396421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (893182176650000000000 : Int) * 34664345267561664396421 = (893182176650000000000 : Int) * 34664345267561664396421 := rfl
  have hBridge38 : ((q11EdgeS002G021082F04AtanReduced - ((q11EdgeS002G021082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082F04AtanReduced * ((q11EdgeS002G021082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G021082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G021082F04AtanDown_exact : rdn q11EdgeS002G021082F04AtanRatio = q11EdgeS002G021082F04AtanDown := by
  have hBridge1 : q11EdgeS002G021082F04AtanRatio = N3.frac (893182176650000000000) (34664345267561664396421) := rfl
  have hInt2 : 0 < (34664345267561664396421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28330671800 : Int) * 34664345267561664396421 ≤ (893182176650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11779578353651554372200 rfl
  have hInt4 : (893182176650000000000 : Int) * 1099511627776 < ((28330671800 : Int)+1) * 34664345267561664396421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22884766913910110024220 rfl
  have hBridge5 : (rdn q11EdgeS002G021082F04AtanRatio) = N3.frac (28330671800) 1099511627776 := root129_rdn_cert (28330671800 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082F04AtanDown = N3.frac (3541333975) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28330671800 : Int) * 137438953472 = (3541333975 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G021082F04AtanRatio) = q11EdgeS002G021082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G021082F04AtanUp_exact : rup q11EdgeS002G021082F04AtanRatio = q11EdgeS002G021082F04AtanUp := by
  have hBridge1 : q11EdgeS002G021082F04AtanRatio = N3.frac (893182176650000000000) (34664345267561664396421) := rfl
  have hInt2 : 0 < (34664345267561664396421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28330671801 : Int)-1) * 34664345267561664396421 < (893182176650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11779578353651554372199 rfl
  have hInt4 : (893182176650000000000 : Int) * 1099511627776 ≤ (28330671801 : Int) * 34664345267561664396421 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22884766913910110024221 rfl
  have hBridge5 : (rup q11EdgeS002G021082F04AtanRatio) = N3.frac (28330671801) 1099511627776 := root129_rup_cert (28330671801 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082F04AtanUp = N3.frac (28330671801) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28330671801 : Int) * 1099511627776 = (28330671801 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G021082F04AtanRatio) = q11EdgeS002G021082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G021082F04AtanH0 : Rat := ((1666232288455661922091644084786792569691251304540382144871367455141891439080201531207148546400851668508088731469457 : Rat) / (693 * 2 ^ 370))
def q11EdgeS002G021082F04AtanH1 : Rat := ((29397997090383015943838045798706746751219612563170400388338063229872963775073231488328404991 : Rat) / (693 * 2 ^ 296))
def q11EdgeS002G021082F04AtanH2 : Rat := ((4668596879802696732438847707366315144316049899979816268832790203679797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS002G021082F04AtanH3 : Rat := ((35306149490598068172133351090476621400773708319 : Rat) / (693 * 2 ^ 148))
def q11EdgeS002G021082F04AtanH4 : Rat := ((207671255829361985696999 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G021082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082F04AtanP1 : Rat := ((12541046322489300625 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G021082F04AtanP2 : Rat := ((157277842862822411291256517601625390625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G021082F04AtanP3 : Rat := ((1972428712843849098474814615935211237417268335898681640625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G021082F04AtanP4 : Rat := ((24736319855582658498713030540095536817641135661184514736357016894683837890625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G021082F04AtanP5 : Rat := ((310219333156773967297803597930920653074406782824183415402472337706787805120771255588531494140625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G021082F04AtanP6 : Rat := ((3890475027250843325566160815692484127907475358443793604726686070775517459229443460489846415814952909946441650390625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G021082F04AtanH6_exact : hsum (-q11EdgeS002G021082F04AtanDown ^ 2) 6 0 = q11EdgeS002G021082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G021082F04AtanDown = N3.frac (3541333975) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3541333975 : Int) * (3541333975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12541046322489300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F04AtanDown ^ 2) = (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) := pow_two q11EdgeS002G021082F04AtanDown
  have hBridge8 : (q11EdgeS002G021082F04AtanDown ^ 2) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F04AtanDown ^ 2)) = N3.frac (-12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G021082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G021082F04AtanH5_exact : hsum (-q11EdgeS002G021082F04AtanDown ^ 2) 5 1 = q11EdgeS002G021082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G021082F04AtanDown = N3.frac (3541333975) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3541333975 : Int) * (3541333975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12541046322489300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F04AtanDown ^ 2) = (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) := pow_two q11EdgeS002G021082F04AtanDown
  have hBridge8 : (q11EdgeS002G021082F04AtanDown ^ 2) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F04AtanDown ^ 2)) = N3.frac (-12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12541046322489300625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F04AtanDown ^ 2)) * q11EdgeS002G021082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082F04AtanDown ^ 2)) * q11EdgeS002G021082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082F04AtanDown ^ 2)) * q11EdgeS002G021082F04AtanH6)) = q11EdgeS002G021082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F04AtanDown ^ 2) 5 0 q11EdgeS002G021082F04AtanH6 q11EdgeS002G021082F04AtanH5 q11EdgeS002G021082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_88a40bd16f524967 : q11EdgeS002G021082F04AtanH4 = N3.frac (207671255829361985696999) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G021082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F04AtanH4_exact : hsum (-q11EdgeS002G021082F04AtanDown ^ 2) 4 2 = q11EdgeS002G021082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G021082F04AtanDown = N3.frac (3541333975) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3541333975 : Int) * (3541333975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12541046322489300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F04AtanDown ^ 2) = (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) := pow_two q11EdgeS002G021082F04AtanDown
  have hBridge8 : (q11EdgeS002G021082F04AtanDown ^ 2) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F04AtanDown ^ 2)) = N3.frac (-12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F04AtanH4 = N3.frac (207671255829361985696999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_88a40bd16f524967
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12541046322489300625 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-12541046322489300625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F04AtanDown ^ 2)) * q11EdgeS002G021082F04AtanH5) = N3.frac (-12541046322489300625) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-12541046322489300625 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207671255829361985696999 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082F04AtanDown ^ 2)) * q11EdgeS002G021082F04AtanH5)) = N3.frac (207671255829361985696999) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207671255829361985696999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207671255829361985696999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082F04AtanDown ^ 2)) * q11EdgeS002G021082F04AtanH5)) = q11EdgeS002G021082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F04AtanDown ^ 2) 4 1 q11EdgeS002G021082F04AtanH5 q11EdgeS002G021082F04AtanH4 q11EdgeS002G021082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d8ddf58a7dc3f38f : q11EdgeS002G021082F04AtanH3 = N3.frac (35306149490598068172133351090476621400773708319) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G021082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F04AtanH3_exact : hsum (-q11EdgeS002G021082F04AtanDown ^ 2) 3 3 = q11EdgeS002G021082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G021082F04AtanDown = N3.frac (3541333975) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3541333975 : Int) * (3541333975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12541046322489300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F04AtanDown ^ 2) = (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) := pow_two q11EdgeS002G021082F04AtanDown
  have hBridge8 : (q11EdgeS002G021082F04AtanDown ^ 2) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F04AtanDown ^ 2)) = N3.frac (-12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F04AtanH3 = N3.frac (35306149490598068172133351090476621400773708319) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d8ddf58a7dc3f38f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F04AtanH4 = N3.frac (207671255829361985696999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_88a40bd16f524967
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12541046322489300625 : Int) * (207671255829361985696999 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-2604414839205554865603807628340460671324375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F04AtanDown ^ 2)) * q11EdgeS002G021082F04AtanH4) = N3.frac (-2604414839205554865603807628340460671324375) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-2604414839205554865603807628340460671324375 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35306149490598068172133351090476621400773708319 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082F04AtanDown ^ 2)) * q11EdgeS002G021082F04AtanH4)) = N3.frac (35306149490598068172133351090476621400773708319) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35306149490598068172133351090476621400773708319 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35306149490598068172133351090476621400773708319 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082F04AtanDown ^ 2)) * q11EdgeS002G021082F04AtanH4)) = q11EdgeS002G021082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F04AtanDown ^ 2) 3 2 q11EdgeS002G021082F04AtanH4 q11EdgeS002G021082F04AtanH3 q11EdgeS002G021082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_af81e21b94d993a0 : q11EdgeS002G021082F04AtanH2 = N3.frac (4668596879802696732438847707366315144316049899979816268832790203679797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G021082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F04AtanH2_exact : hsum (-q11EdgeS002G021082F04AtanDown ^ 2) 2 4 = q11EdgeS002G021082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G021082F04AtanDown = N3.frac (3541333975) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3541333975 : Int) * (3541333975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12541046322489300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F04AtanDown ^ 2) = (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) := pow_two q11EdgeS002G021082F04AtanDown
  have hBridge8 : (q11EdgeS002G021082F04AtanDown ^ 2) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F04AtanDown ^ 2)) = N3.frac (-12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F04AtanH2 = N3.frac (4668596879802696732438847707366315144316049899979816268832790203679797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_af81e21b94d993a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F04AtanH3 = N3.frac (35306149490598068172133351090476621400773708319) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d8ddf58a7dc3f38f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12541046322489300625 : Int) * (35306149490598068172133351090476621400773708319 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-442776056230322397442531291967173978317074245067582703682054399375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F04AtanDown ^ 2)) * q11EdgeS002G021082F04AtanH3) = N3.frac (-442776056230322397442531291967173978317074245067582703682054399375) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-442776056230322397442531291967173978317074245067582703682054399375 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4668596879802696732438847707366315144316049899979816268832790203679797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082F04AtanDown ^ 2)) * q11EdgeS002G021082F04AtanH3)) = N3.frac (4668596879802696732438847707366315144316049899979816268832790203679797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4668596879802696732438847707366315144316049899979816268832790203679797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4668596879802696732438847707366315144316049899979816268832790203679797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082F04AtanDown ^ 2)) * q11EdgeS002G021082F04AtanH3)) = q11EdgeS002G021082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F04AtanDown ^ 2) 2 3 q11EdgeS002G021082F04AtanH3 q11EdgeS002G021082F04AtanH2 q11EdgeS002G021082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3488b3361cdd7e1d : q11EdgeS002G021082F04AtanH1 = N3.frac (29397997090383015943838045798706746751219612563170400388338063229872963775073231488328404991) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G021082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F04AtanH1_exact : hsum (-q11EdgeS002G021082F04AtanDown ^ 2) 1 5 = q11EdgeS002G021082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G021082F04AtanDown = N3.frac (3541333975) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3541333975 : Int) * (3541333975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12541046322489300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F04AtanDown ^ 2) = (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) := pow_two q11EdgeS002G021082F04AtanDown
  have hBridge8 : (q11EdgeS002G021082F04AtanDown ^ 2) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F04AtanDown ^ 2)) = N3.frac (-12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F04AtanH1 = N3.frac (29397997090383015943838045798706746751219612563170400388338063229872963775073231488328404991) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3488b3361cdd7e1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F04AtanH2 = N3.frac (4668596879802696732438847707366315144316049899979816268832790203679797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_af81e21b94d993a0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12541046322489300625 : Int) * (4668596879802696732438847707366315144316049899979816268832790203679797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-11709817946126926662638827703650448960962370381554230221214507680916240259942207194394625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F04AtanDown ^ 2)) * q11EdgeS002G021082F04AtanH2) = N3.frac (-11709817946126926662638827703650448960962370381554230221214507680916240259942207194394625) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-11709817946126926662638827703650448960962370381554230221214507680916240259942207194394625 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29397997090383015943838045798706746751219612563170400388338063229872963775073231488328404991 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082F04AtanDown ^ 2)) * q11EdgeS002G021082F04AtanH2)) = N3.frac (29397997090383015943838045798706746751219612563170400388338063229872963775073231488328404991) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29397997090383015943838045798706746751219612563170400388338063229872963775073231488328404991 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29397997090383015943838045798706746751219612563170400388338063229872963775073231488328404991 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082F04AtanDown ^ 2)) * q11EdgeS002G021082F04AtanH2)) = q11EdgeS002G021082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F04AtanDown ^ 2) 1 4 q11EdgeS002G021082F04AtanH2 q11EdgeS002G021082F04AtanH1 q11EdgeS002G021082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_08fb6637430ab555 : q11EdgeS002G021082F04AtanH0 = N3.frac (1666232288455661922091644084786792569691251304540382144871367455141891439080201531207148546400851668508088731469457) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G021082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F04AtanH0_exact : hsum (-q11EdgeS002G021082F04AtanDown ^ 2) 0 6 = q11EdgeS002G021082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G021082F04AtanDown = N3.frac (3541333975) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3541333975 : Int) * (3541333975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12541046322489300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F04AtanDown ^ 2) = (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) := pow_two q11EdgeS002G021082F04AtanDown
  have hBridge8 : (q11EdgeS002G021082F04AtanDown ^ 2) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F04AtanDown ^ 2)) = N3.frac (-12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F04AtanH0 = N3.frac (1666232288455661922091644084786792569691251304540382144871367455141891439080201531207148546400851668508088731469457) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_08fb6637430ab555
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F04AtanH1 = N3.frac (29397997090383015943838045798706746751219612563170400388338063229872963775073231488328404991) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3488b3361cdd7e1d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12541046322489300625 : Int) * (29397997090383015943838045798706746751219612563170400388338063229872963775073231488328404991 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-368681643298899082023810074018243719409054006526701618388851568453115829928287744883101220928515761869349419375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F04AtanDown ^ 2)) * q11EdgeS002G021082F04AtanH1) = N3.frac (-368681643298899082023810074018243719409054006526701618388851568453115829928287744883101220928515761869349419375) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-368681643298899082023810074018243719409054006526701618388851568453115829928287744883101220928515761869349419375 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1666232288455661922091644084786792569691251304540382144871367455141891439080201531207148546400851668508088731469457 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082F04AtanDown ^ 2)) * q11EdgeS002G021082F04AtanH1)) = N3.frac (1666232288455661922091644084786792569691251304540382144871367455141891439080201531207148546400851668508088731469457) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1666232288455661922091644084786792569691251304540382144871367455141891439080201531207148546400851668508088731469457 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1666232288455661922091644084786792569691251304540382144871367455141891439080201531207148546400851668508088731469457 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082F04AtanDown ^ 2)) * q11EdgeS002G021082F04AtanH1)) = q11EdgeS002G021082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F04AtanDown ^ 2) 0 5 q11EdgeS002G021082F04AtanH1 q11EdgeS002G021082F04AtanH0 q11EdgeS002G021082F04AtanH1_exact hBridge33
theorem q11EdgeS002G021082F04AtanP0_exact : (q11EdgeS002G021082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G021082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G021082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0862132f911d3cbf : q11EdgeS002G021082F04AtanP1 = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G021082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F04AtanP1_exact : (q11EdgeS002G021082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G021082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G021082F04AtanP1 = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0862132f911d3cbf
  have hBridge2 : q11EdgeS002G021082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082F04AtanDown = N3.frac (3541333975) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3541333975 : Int) * (3541333975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12541046322489300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F04AtanDown ^ 2) = (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) := pow_two q11EdgeS002G021082F04AtanDown
  have hBridge10 : (q11EdgeS002G021082F04AtanDown ^ 2) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12541046322489300625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12541046322489300625 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F04AtanP0 * (q11EdgeS002G021082F04AtanDown ^ 2)) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12541046322489300625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (12541046322489300625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F04AtanP0 * (q11EdgeS002G021082F04AtanDown ^ 2)) = q11EdgeS002G021082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F04AtanDown ^ 2) 0 q11EdgeS002G021082F04AtanP0 q11EdgeS002G021082F04AtanP1 q11EdgeS002G021082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2e1ec18ebc2cc5c4 : q11EdgeS002G021082F04AtanP2 = N3.frac (157277842862822411291256517601625390625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G021082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F04AtanP2_exact : (q11EdgeS002G021082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G021082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G021082F04AtanP2 = N3.frac (157277842862822411291256517601625390625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2e1ec18ebc2cc5c4
  have hBridge2 : q11EdgeS002G021082F04AtanP1 = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0862132f911d3cbf
  have hBridge3 : q11EdgeS002G021082F04AtanDown = N3.frac (3541333975) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3541333975 : Int) * (3541333975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12541046322489300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F04AtanDown ^ 2) = (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) := pow_two q11EdgeS002G021082F04AtanDown
  have hBridge10 : (q11EdgeS002G021082F04AtanDown ^ 2) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12541046322489300625 : Int) * (12541046322489300625 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (157277842862822411291256517601625390625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F04AtanP1 * (q11EdgeS002G021082F04AtanDown ^ 2)) = N3.frac (157277842862822411291256517601625390625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (157277842862822411291256517601625390625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (157277842862822411291256517601625390625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F04AtanP1 * (q11EdgeS002G021082F04AtanDown ^ 2)) = q11EdgeS002G021082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F04AtanDown ^ 2) 1 q11EdgeS002G021082F04AtanP1 q11EdgeS002G021082F04AtanP2 q11EdgeS002G021082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_38a35c5b22e4fc43 : q11EdgeS002G021082F04AtanP3 = N3.frac (1972428712843849098474814615935211237417268335898681640625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G021082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F04AtanP3_exact : (q11EdgeS002G021082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G021082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G021082F04AtanP3 = N3.frac (1972428712843849098474814615935211237417268335898681640625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_38a35c5b22e4fc43
  have hBridge2 : q11EdgeS002G021082F04AtanP2 = N3.frac (157277842862822411291256517601625390625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2e1ec18ebc2cc5c4
  have hBridge3 : q11EdgeS002G021082F04AtanDown = N3.frac (3541333975) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3541333975 : Int) * (3541333975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12541046322489300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F04AtanDown ^ 2) = (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) := pow_two q11EdgeS002G021082F04AtanDown
  have hBridge10 : (q11EdgeS002G021082F04AtanDown ^ 2) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (157277842862822411291256517601625390625 : Int) * (12541046322489300625 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1972428712843849098474814615935211237417268335898681640625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F04AtanP2 * (q11EdgeS002G021082F04AtanDown ^ 2)) = N3.frac (1972428712843849098474814615935211237417268335898681640625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1972428712843849098474814615935211237417268335898681640625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1972428712843849098474814615935211237417268335898681640625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F04AtanP2 * (q11EdgeS002G021082F04AtanDown ^ 2)) = q11EdgeS002G021082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F04AtanDown ^ 2) 2 q11EdgeS002G021082F04AtanP2 q11EdgeS002G021082F04AtanP3 q11EdgeS002G021082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4f8338db3e24b91b : q11EdgeS002G021082F04AtanP4 = N3.frac (24736319855582658498713030540095536817641135661184514736357016894683837890625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G021082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F04AtanP4_exact : (q11EdgeS002G021082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G021082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G021082F04AtanP4 = N3.frac (24736319855582658498713030540095536817641135661184514736357016894683837890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4f8338db3e24b91b
  have hBridge2 : q11EdgeS002G021082F04AtanP3 = N3.frac (1972428712843849098474814615935211237417268335898681640625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_38a35c5b22e4fc43
  have hBridge3 : q11EdgeS002G021082F04AtanDown = N3.frac (3541333975) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3541333975 : Int) * (3541333975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12541046322489300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F04AtanDown ^ 2) = (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) := pow_two q11EdgeS002G021082F04AtanDown
  have hBridge10 : (q11EdgeS002G021082F04AtanDown ^ 2) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1972428712843849098474814615935211237417268335898681640625 : Int) * (12541046322489300625 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (24736319855582658498713030540095536817641135661184514736357016894683837890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F04AtanP3 * (q11EdgeS002G021082F04AtanDown ^ 2)) = N3.frac (24736319855582658498713030540095536817641135661184514736357016894683837890625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24736319855582658498713030540095536817641135661184514736357016894683837890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (24736319855582658498713030540095536817641135661184514736357016894683837890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F04AtanP3 * (q11EdgeS002G021082F04AtanDown ^ 2)) = q11EdgeS002G021082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F04AtanDown ^ 2) 3 q11EdgeS002G021082F04AtanP3 q11EdgeS002G021082F04AtanP4 q11EdgeS002G021082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6ab14619b1b9d96b : q11EdgeS002G021082F04AtanP5 = N3.frac (310219333156773967297803597930920653074406782824183415402472337706787805120771255588531494140625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G021082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F04AtanP5_exact : (q11EdgeS002G021082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G021082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G021082F04AtanP5 = N3.frac (310219333156773967297803597930920653074406782824183415402472337706787805120771255588531494140625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6ab14619b1b9d96b
  have hBridge2 : q11EdgeS002G021082F04AtanP4 = N3.frac (24736319855582658498713030540095536817641135661184514736357016894683837890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4f8338db3e24b91b
  have hBridge3 : q11EdgeS002G021082F04AtanDown = N3.frac (3541333975) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3541333975 : Int) * (3541333975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12541046322489300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F04AtanDown ^ 2) = (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) := pow_two q11EdgeS002G021082F04AtanDown
  have hBridge10 : (q11EdgeS002G021082F04AtanDown ^ 2) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24736319855582658498713030540095536817641135661184514736357016894683837890625 : Int) * (12541046322489300625 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (310219333156773967297803597930920653074406782824183415402472337706787805120771255588531494140625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F04AtanP4 * (q11EdgeS002G021082F04AtanDown ^ 2)) = N3.frac (310219333156773967297803597930920653074406782824183415402472337706787805120771255588531494140625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (310219333156773967297803597930920653074406782824183415402472337706787805120771255588531494140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (310219333156773967297803597930920653074406782824183415402472337706787805120771255588531494140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F04AtanP4 * (q11EdgeS002G021082F04AtanDown ^ 2)) = q11EdgeS002G021082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F04AtanDown ^ 2) 4 q11EdgeS002G021082F04AtanP4 q11EdgeS002G021082F04AtanP5 q11EdgeS002G021082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7b2f16a33f97cbb3 : q11EdgeS002G021082F04AtanP6 = N3.frac (3890475027250843325566160815692484127907475358443793604726686070775517459229443460489846415814952909946441650390625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G021082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F04AtanP6_exact : (q11EdgeS002G021082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G021082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G021082F04AtanP6 = N3.frac (3890475027250843325566160815692484127907475358443793604726686070775517459229443460489846415814952909946441650390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_7b2f16a33f97cbb3
  have hBridge2 : q11EdgeS002G021082F04AtanP5 = N3.frac (310219333156773967297803597930920653074406782824183415402472337706787805120771255588531494140625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6ab14619b1b9d96b
  have hBridge3 : q11EdgeS002G021082F04AtanDown = N3.frac (3541333975) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3541333975 : Int) * (3541333975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12541046322489300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F04AtanDown ^ 2) = (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanDown) := pow_two q11EdgeS002G021082F04AtanDown
  have hBridge10 : (q11EdgeS002G021082F04AtanDown ^ 2) = N3.frac (12541046322489300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (310219333156773967297803597930920653074406782824183415402472337706787805120771255588531494140625 : Int) * (12541046322489300625 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (3890475027250843325566160815692484127907475358443793604726686070775517459229443460489846415814952909946441650390625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F04AtanP5 * (q11EdgeS002G021082F04AtanDown ^ 2)) = N3.frac (3890475027250843325566160815692484127907475358443793604726686070775517459229443460489846415814952909946441650390625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3890475027250843325566160815692484127907475358443793604726686070775517459229443460489846415814952909946441650390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (3890475027250843325566160815692484127907475358443793604726686070775517459229443460489846415814952909946441650390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F04AtanP5 * (q11EdgeS002G021082F04AtanDown ^ 2)) = q11EdgeS002G021082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F04AtanDown ^ 2) 5 q11EdgeS002G021082F04AtanP5 q11EdgeS002G021082F04AtanP6 q11EdgeS002G021082F04AtanP5_exact hBridge19
def q11EdgeS002G021082F04AtanSeries : QI := ⟨((1448990250916802583131397490347399574730531433941544666646366589558990254423864546693282234620556879187556958884812397556823721092235577264139330525 : Rat) / (9009 * 2 ^ 481)), ((1448990250967959536800329960049189607073192870012105568199176453290304657189927714223333879479046379198628099960239456965548322975003562367730654243 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS002G021082F04AtanShifted : QI := ⟨((1448990250916802583131397490347399574730531433941544666646366589558990254423864546693282234620556879187556958884812397556823721092235577264139330525 : Rat) / (9009 * 2 ^ 481)), ((1448990250967959536800329960049189607073192870012105568199176453290304657189927714223333879479046379198628099960239456965548322975003562367730654243 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS002G021082F04AtanPositive : QI := ⟨((8287871925171476375965715462668691069328938371551147849756590372453968859237758894556916606669886175025760771445448365631255916334984344413452122299618332233325389 : Rat) / (859165191650390625 * 2 ^ 481)), ((8287871925176355083274500977175961669883197627008322842702995885302250877302921993657287145840033325516303137273048563527308602082845778182701297547473240377631923 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS002G021082F04AtanValue : QI := ⟨((212348052703 : Rat) / 137438953472), ((849392210813 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_da73a1269d92c7c6 : q11EdgeS002G021082F04AtanSeries.lo = N3.frac (1448990250916802583131397490347399574730531433941544666646366589558990254423864546693282234620556879187556958884812397556823721092235577264139330525) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G021082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e6ba397354b9310 : q11EdgeS002G021082F04AtanSeries.hi = N3.frac (1448990250967959536800329960049189607073192870012105568199176453290304657189927714223333879479046379198628099960239456965548322975003562367730654243) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G021082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F04AtanSeries_exact : atser q11EdgeS002G021082F04AtanRatio = q11EdgeS002G021082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G021082F04AtanRatio q11EdgeS002G021082F04AtanDown q11EdgeS002G021082F04AtanUp q11EdgeS002G021082F04AtanH0 q11EdgeS002G021082F04AtanP6 q11EdgeS002G021082F04AtanSeries
    q11EdgeS002G021082F04AtanDown_exact q11EdgeS002G021082F04AtanUp_exact q11EdgeS002G021082F04AtanH0_exact q11EdgeS002G021082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F04AtanDown = N3.frac (3541333975) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G021082F04AtanUp = N3.frac (28330671801) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G021082F04AtanH0 = N3.frac (1666232288455661922091644084786792569691251304540382144871367455141891439080201531207148546400851668508088731469457) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_08fb6637430ab555
  have hBridge7 : q11EdgeS002G021082F04AtanP6 = N3.frac (3890475027250843325566160815692484127907475358443793604726686070775517459229443460489846415814952909946441650390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_7b2f16a33f97cbb3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (3541333975 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3541333975 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G021082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (3541333975 : Int) * (1666232288455661922091644084786792569691251304540382144871367455141891439080201531207148546400851668508088731469457 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (5900685013350035845816942261063249158325183505031927049116345573603268598976360432310897910241199982623132187067439748901575 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanH0) = N3.frac (5900685013350035845816942261063249158325183505031927049116345573603268598976360432310897910241199982623132187067439748901575) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3541333975 : Int) * (3890475027250843325566160815692484127907475358443793604726686070775517459229443460489846415814952909946441650390625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (13777471392892462316229431406925507194306988143332309420306333971596594576574905446974263254857470053018449246883392333984375 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanP6) = N3.frac (13777471392892462316229431406925507194306988143332309420306333971596594576574905446974263254857470053018449246883392333984375) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13777471392892462316229431406925507194306988143332309420306333971596594576574905446974263254857470053018449246883392333984375 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (13777471392892462316229431406925507194306988143332309420306333971596594576574905446974263254857470053018449246883392333984375 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanP6) / (13 : Rat)) = N3.frac (13777471392892462316229431406925507194306988143332309420306333971596594576574905446974263254857470053018449246883392333984375) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((5900685013350035845816942261063249158325183505031927049116345573603268598976360432310897910241199982623132187067439748901575 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (13777471392892462316229431406925507194306988143332309420306333971596594576574905446974263254857470053018449246883392333984375 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1448990250916802583131397490347399574730531433941544666646366589558990254423864546693282234620556879187556958884812397556823721092235577264139330525 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanH0) - ((q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanP6) / (13 : Rat))) = N3.frac (1448990250916802583131397490347399574730531433941544666646366589558990254423864546693282234620556879187556958884812397556823721092235577264139330525) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((5900685013350035845816942261063249158325183505031927049116345573603268598976360432310897910241199982623132187067439748901575 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (13777471392892462316229431406925507194306988143332309420306333971596594576574905446974263254857470053018449246883392333984375 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1448990250916802583150493065697948527500825425871543419617676075125648835280409125577915114703689698137063287756044851050307291748415959039041674275 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanH0) + ((q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanP6) / (13 : Rat))) = N3.frac (1448990250916802583150493065697948527500825425871543419617676075125648835280409125577915114703689698137063287756044851050307291748415959039041674275) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28330671801 : Int) * 137438953472 - (3541333975 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G021082F04AtanUp - q11EdgeS002G021082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1448990250916802583150493065697948527500825425871543419617676075125648835280409125577915114703689698137063287756044851050307291748415959039041674275 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1448990250967959536800329960049189607073192870012105568199176453290304657189927714223333879479046379198628099960239456965548322975003562367730654243 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanH0) + ((q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G021082F04AtanUp - q11EdgeS002G021082F04AtanDown)) = N3.frac (1448990250967959536800329960049189607073192870012105568199176453290304657189927714223333879479046379198628099960239456965548322975003562367730654243) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G021082F04AtanSeries.lo = N3.frac (1448990250916802583131397490347399574730531433941544666646366589558990254423864546693282234620556879187556958884812397556823721092235577264139330525) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_da73a1269d92c7c6
  have hBridge52 : q11EdgeS002G021082F04AtanSeries.hi = N3.frac (1448990250967959536800329960049189607073192870012105568199176453290304657189927714223333879479046379198628099960239456965548322975003562367730654243) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1e6ba397354b9310
  have hInt53 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1448990250916802583131397490347399574730531433941544666646366589558990254423864546693282234620556879187556958884812397556823721092235577264139330525 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1448990250916802583131397490347399574730531433941544666646366589558990254423864546693282234620556879187556958884812397556823721092235577264139330525 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanH0) - ((q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanP6) / (13 : Rat))) = q11EdgeS002G021082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1448990250967959536800329960049189607073192870012105568199176453290304657189927714223333879479046379198628099960239456965548322975003562367730654243 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1448990250967959536800329960049189607073192870012105568199176453290304657189927714223333879479046379198628099960239456965548322975003562367730654243 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanH0) + ((q11EdgeS002G021082F04AtanDown * q11EdgeS002G021082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G021082F04AtanUp - q11EdgeS002G021082F04AtanDown)) = q11EdgeS002G021082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_799203e7094a4596 : q11EdgeS002G021082F04AtanShifted.lo = N3.frac (1448990250916802583131397490347399574730531433941544666646366589558990254423864546693282234620556879187556958884812397556823721092235577264139330525) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G021082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d33b7a167dbd5f92 : q11EdgeS002G021082F04AtanShifted.hi = N3.frac (1448990250967959536800329960049189607073192870012105568199176453290304657189927714223333879479046379198628099960239456965548322975003562367730654243) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G021082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F04AtanShifted_exact : atanS q11EdgeS002G021082F04AtanReduced = q11EdgeS002G021082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G021082F04AtanReduced q11EdgeS002G021082F04AtanRatio q11EdgeS002G021082F04AtanIndex q11EdgeS002G021082F04AtanSeries q11EdgeS002G021082F04AtanShifted
    q11EdgeS002G021082F04AtanIndex_exact q11EdgeS002G021082F04AtanRatio_exact q11EdgeS002G021082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F04AtanSeries.lo = N3.frac (1448990250916802583131397490347399574730531433941544666646366589558990254423864546693282234620556879187556958884812397556823721092235577264139330525) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_da73a1269d92c7c6
  have hBridge5 : q11EdgeS002G021082F04AtanSeries.hi = N3.frac (1448990250967959536800329960049189607073192870012105568199176453290304657189927714223333879479046379198628099960239456965548322975003562367730654243) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1e6ba397354b9310
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (1448990250916802583131397490347399574730531433941544666646366589558990254423864546693282234620556879187556958884812397556823721092235577264139330525 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1448990250916802583131397490347399574730531433941544666646366589558990254423864546693282234620556879187556958884812397556823721092235577264139330525 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G021082F04AtanSeries.lo) = N3.frac (1448990250916802583131397490347399574730531433941544666646366589558990254423864546693282234620556879187556958884812397556823721092235577264139330525) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (1448990250967959536800329960049189607073192870012105568199176453290304657189927714223333879479046379198628099960239456965548322975003562367730654243 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1448990250967959536800329960049189607073192870012105568199176453290304657189927714223333879479046379198628099960239456965548322975003562367730654243 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G021082F04AtanSeries.hi) = N3.frac (1448990250967959536800329960049189607073192870012105568199176453290304657189927714223333879479046379198628099960239456965548322975003562367730654243) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G021082F04AtanShifted.lo = N3.frac (1448990250916802583131397490347399574730531433941544666646366589558990254423864546693282234620556879187556958884812397556823721092235577264139330525) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_799203e7094a4596
  have hBridge17 : q11EdgeS002G021082F04AtanShifted.hi = N3.frac (1448990250967959536800329960049189607073192870012105568199176453290304657189927714223333879479046379198628099960239456965548322975003562367730654243) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d33b7a167dbd5f92
  have hInt18 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1448990250916802583131397490347399574730531433941544666646366589558990254423864546693282234620556879187556958884812397556823721092235577264139330525 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1448990250916802583131397490347399574730531433941544666646366589558990254423864546693282234620556879187556958884812397556823721092235577264139330525 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G021082F04AtanSeries.lo) = q11EdgeS002G021082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1448990250967959536800329960049189607073192870012105568199176453290304657189927714223333879479046379198628099960239456965548322975003562367730654243 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1448990250967959536800329960049189607073192870012105568199176453290304657189927714223333879479046379198628099960239456965548322975003562367730654243 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G021082F04AtanSeries.hi) = q11EdgeS002G021082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G021082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dded51a9343cb29c : q11EdgeS002G021082F04AtanPositive.lo = N3.frac (8287871925171476375965715462668691069328938371551147849756590372453968859237758894556916606669886175025760771445448365631255916334984344413452122299618332233325389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G021082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c26e26cbcf7a9fb9 : q11EdgeS002G021082F04AtanPositive.hi = N3.frac (8287871925176355083274500977175961669883197627008322842702995885302250877302921993657287145840033325516303137273048563527308602082845778182701297547473240377631923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G021082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F04AtanPositive_exact : atanP q11EdgeS002G021082F04AtanMagnitude = q11EdgeS002G021082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G021082F04AtanMagnitude q11EdgeS002G021082F04AtanReduced q11EdgeS002G021082F04AtanShifted q11EdgeS002G021082F04AtanPositive
    q11EdgeS002G021082F04AtanReduced_exact q11EdgeS002G021082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F04AtanMagnitude = N3.frac (34664345267561664396421) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (1 : Int) * 893182176650000000000 < (34664345267561664396421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33771163090911664396420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G021082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G021082F04AtanShifted.lo = N3.frac (1448990250916802583131397490347399574730531433941544666646366589558990254423864546693282234620556879187556958884812397556823721092235577264139330525) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_799203e7094a4596
  have hBridge24 : q11EdgeS002G021082F04AtanShifted.hi = N3.frac (1448990250967959536800329960049189607073192870012105568199176453290304657189927714223333879479046379198628099960239456965548322975003562367730654243) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d33b7a167dbd5f92
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (1448990250967959536800329960049189607073192870012105568199176453290304657189927714223333879479046379198628099960239456965548322975003562367730654243 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8287871925171476375965715462668691069328938371551147849756590372453968859237758894556916606669886175025760771445448365631255916334984344413452122299618332233325389 : Int) * 100000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082F04AtanShifted.hi) = N3.frac (8287871925171476375965715462668691069328938371551147849756590372453968859237758894556916606669886175025760771445448365631255916334984344413452122299618332233325389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (1448990250916802583131397490347399574730531433941544666646366589558990254423864546693282234620556879187556958884812397556823721092235577264139330525 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8287871925176355083274500977175961669883197627008322842702995885302250877302921993657287145840033325516303137273048563527308602082845778182701297547473240377631923 : Int) * 200000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082F04AtanShifted.lo) = N3.frac (8287871925176355083274500977175961669883197627008322842702995885302250877302921993657287145840033325516303137273048563527308602082845778182701297547473240377631923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G021082F04AtanPositive.lo = N3.frac (8287871925171476375965715462668691069328938371551147849756590372453968859237758894556916606669886175025760771445448365631255916334984344413452122299618332233325389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dded51a9343cb29c
  have hBridge46 : q11EdgeS002G021082F04AtanPositive.hi = N3.frac (8287871925176355083274500977175961669883197627008322842702995885302250877302921993657287145840033325516303137273048563527308602082845778182701297547473240377631923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c26e26cbcf7a9fb9
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8287871925171476375965715462668691069328938371551147849756590372453968859237758894556916606669886175025760771445448365631255916334984344413452122299618332233325389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8287871925171476375965715462668691069328938371551147849756590372453968859237758894556916606669886175025760771445448365631255916334984344413452122299618332233325389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082F04AtanShifted.hi) = q11EdgeS002G021082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8287871925176355083274500977175961669883197627008322842702995885302250877302921993657287145840033325516303137273048563527308602082845778182701297547473240377631923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8287871925176355083274500977175961669883197627008322842702995885302250877302921993657287145840033325516303137273048563527308602082845778182701297547473240377631923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082F04AtanShifted.lo) = q11EdgeS002G021082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G021082F04AtanValue_exact : atanI q11EdgeS002G021082F04AtanArgument = q11EdgeS002G021082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G021082F04AtanArgument q11EdgeS002G021082F04AtanMagnitude q11EdgeS002G021082F04AtanPositive q11EdgeS002G021082F04AtanValue
    q11EdgeS002G021082F04AtanMagnitude_exact q11EdgeS002G021082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F04AtanArgument = N3.frac (34664345267561664396421) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (0 : Int) * 893182176650000000000 ≤ (34664345267561664396421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34664345267561664396421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G021082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082F04AtanPositive.lo = N3.frac (8287871925171476375965715462668691069328938371551147849756590372453968859237758894556916606669886175025760771445448365631255916334984344413452122299618332233325389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dded51a9343cb29c
  have hBridge10 : q11EdgeS002G021082F04AtanPositive.hi = N3.frac (8287871925176355083274500977175961669883197627008322842702995885302250877302921993657287145840033325516303137273048563527308602082845778182701297547473240377631923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c26e26cbcf7a9fb9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1698784421624 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8287871925171476375965715462668691069328938371551147849756590372453968859237758894556916606669886175025760771445448365631255916334984344413452122299618332233325389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 221850541677923731952287916450013000529832101181758088365540183263964824425479754766019140802164328075651248517601073402157534323429646526937657393967892858404864 rfl
  have hInt13 : (8287871925171476375965715462668691069328938371551147849756590372453968859237758894556916606669886175025760771445448365631255916334984344413452122299618332233325389 : Int) * 1099511627776 < ((1698784421624 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5142344841355213401172408708917463510183577449917775965072674128195571536320382914542421579278974124106905060700376882542874740474907939365619142606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS002G021082F04AtanPositive.lo) = N3.frac (1698784421624) 1099511627776 := root129_rdn_cert (1698784421624 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1698784421626 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8287871925176355083274500977175961669883197627008322842702995885302250877302921993657287145840033325516303137273048563527308602082845778182701297547473240377631923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 221850573170215920366351893405218267448710103065867794921969679742145594456829813180840082025299420087865915728242069144846214045467910748819163411404597911093247 rfl
  have hInt17 : (8287871925176355083274500977175961669883197627008322842702995885302250877302921993657287145840033325516303137273048563527308602082845778182701297547473240377631923 : Int) * 1099511627776 ≤ (1698784421626 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5142344809862921212758344731962258243264699448033666258516244631717390766289032856127600638055839032094690393489735886800186060752869675143737636588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS002G021082F04AtanPositive.hi) = N3.frac (1698784421626) 1099511627776 := root129_rup_cert (1698784421626 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G021082F04AtanValue.lo = N3.frac (212348052703) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G021082F04AtanValue.hi = N3.frac (849392210813) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1698784421624 : Int) * 137438953472 = (212348052703 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G021082F04AtanPositive.lo) = q11EdgeS002G021082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1698784421626 : Int) * 549755813888 = (849392210813 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G021082F04AtanPositive.hi) = q11EdgeS002G021082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G021082F04 : EV := ⟨⟨((7352011072075 : Rat) / 1099511627776), ((3676005536167 : Rat) / 549755813888)⟩, ⟨((4245299938695 : Rat) / 2199023255552), ((2122649969385 : Rat) / 1099511627776)⟩, ⟨((212348052703 : Rat) / 137438953472), ((849392210813 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G021082F04AtU_exact : edge q11EdgeS002G021082F04U q11EdgeS002G021082Y = q11EdgeS002G021082F04 := by
  refine q11Edge082_exact q11EdgeS002G021082F04U q11EdgeS002G021082Y q11EdgeS002G021082F04LogArgument q11EdgeS002G021082F04AtanArgument q11EdgeS002G021082F04LogValue q11EdgeS002G021082F04AtanValue q11EdgeS002G021082F04
    q11EdgeS002G021082F04LogArgument_exact q11EdgeS002G021082F04AtanArgument_exact q11EdgeS002G021082F04LogValue_exact q11EdgeS002G021082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F04U = N3.frac (34664345267561664396421) (5030425598317546645000) := rfl
  have hBridge5 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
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
  have hInt17 : 0 < (5030425598317546645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5030425598317546644999 rfl
  have hInt18 : (0 : Int) * 5030425598317546645000 ≤ (34664345267561664396421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34664345267561664396421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G021082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006085119663509329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006085119663509328 rfl
  have hInt22 : (0 : Int) * 1006085119663509329 ≤ (178636435330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178636435330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G021082F04LogValue.lo = N3.frac (4245299938695) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G021082F04LogValue.hi = N3.frac (2122649969385) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4245299938695 : Int) * (2199023255552 : Int) = (4245299938695 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F04LogValue.lo) = N3.frac (4245299938695) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2122649969385 : Int) * (1099511627776 : Int) = (2122649969385 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F04LogValue.hi) = N3.frac (2122649969385) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G021082F04AtanValue.lo = N3.frac (212348052703) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G021082F04AtanValue.hi = N3.frac (849392210813) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4245299938695 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2046276683143 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F04LogValue.lo) - (1 : Rat)) = N3.frac (2046276683143) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34664345267561664396421 : Int) * (2046276683143 : Int) * (11062022876024368877173515223040000 : Int) = (70932841457429831492328878960231203 : Int) * 5030425598317546645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F04LogValue.lo) - (1 : Rat))) = N3.frac (70932841457429831492328878960231203) (11062022876024368877173515223040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1080275671486754773161476096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (178636435330000000 : Int) * (212348052703 : Int) * (1080275671486754773161476096 : Int) = (296352337376022587476484375 : Int) * 1006085119663509329 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G021082Y * q11EdgeS002G021082F04AtanValue.lo) = N3.frac (296352337376022587476484375) (1080275671486754773161476096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1080275671486754773161476096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((70932841457429831492328878960231203 : Int) * 1080275671486754773161476096 + (296352337376022587476484375 : Int) * 11062022876024368877173515223040000) * (11062022876024368877173515223040000 : Int) = (73967489392160302788088078960231203 : Int) * 11062022876024368877173515223040000 * 1080275671486754773161476096 := rfl
  have hBridge57 : ((q11EdgeS002G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F04AtanValue.lo)) = N3.frac (73967489392160302788088078960231203) (11062022876024368877173515223040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2122649969385 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1023138341609 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F04LogValue.hi) - (1 : Rat)) = N3.frac (1023138341609) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34664345267561664396421 : Int) * (1023138341609 : Int) * (5531011438012184438586757611520000 : Int) = (35466420730014828693698001894981389 : Int) * 5030425598317546645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F04LogValue.hi) - (1 : Rat))) = N3.frac (35466420730014828693698001894981389) (5531011438012184438586757611520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4321102685947019092645904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (178636435330000000 : Int) * (849392210813 : Int) * (4321102685947019092645904384 : Int) = (1185409349505485947056953125 : Int) * 1006085119663509329 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G021082Y * q11EdgeS002G021082F04AtanValue.hi) = N3.frac (1185409349505485947056953125) (4321102685947019092645904384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4321102685947019092645904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((35466420730014828693698001894981389 : Int) * 4321102685947019092645904384 + (1185409349505485947056953125 : Int) * 5531011438012184438586757611520000) * (5531011438012184438586757611520000 : Int) = (36983744697381850705930901894981389 : Int) * 5531011438012184438586757611520000 * 4321102685947019092645904384 := rfl
  have hBridge77 : ((q11EdgeS002G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F04AtanValue.hi)) = N3.frac (36983744697381850705930901894981389) (5531011438012184438586757611520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11062022876024368877173515223040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7352011072075 : Int) * 11062022876024368877173515223040000 ≤ (73967489392160302788088078960231203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92289166035229685984439228694528 rfl
  have hInt80 : (73967489392160302788088078960231203 : Int) * 1099511627776 < ((7352011072075 : Int)+1) * 11062022876024368877173515223040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10969733709989139191189075994345471 rfl
  have hBridge81 : (rdn ((q11EdgeS002G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F04AtanValue.lo))) = N3.frac (7352011072075) 1099511627776 := root129_rdn_cert (7352011072075 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5531011438012184438586757611520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7352011072334 : Int)-1) * 5531011438012184438586757611520000 < (36983744697381850705930901894981389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4278722863497229406044990539300863 rfl
  have hInt84 : (36983744697381850705930901894981389 : Int) * 1099511627776 ≤ (7352011072334 : Int) * 5531011438012184438586757611520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1252288574514955032541767072219136 rfl
  have hBridge85 : (rup ((q11EdgeS002G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F04AtanValue.hi))) = N3.frac (7352011072334) 1099511627776 := root129_rup_cert (7352011072334 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G021082F04.g.lo = N3.frac (7352011072075) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7352011072075 : Int) * 1099511627776 = (7352011072075 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F04AtanValue.lo))) = q11EdgeS002G021082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G021082F04.g.hi = N3.frac (3676005536167) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7352011072334 : Int) * 549755813888 = (3676005536167 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F04AtanValue.hi))) = q11EdgeS002G021082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G021082F04.l.lo = N3.frac (4245299938695) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4245299938695 : Int) * 2199023255552 = (4245299938695 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F04LogValue.lo) = q11EdgeS002G021082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G021082F04.l.hi = N3.frac (2122649969385) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2122649969385 : Int) * 1099511627776 = (2122649969385 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F04LogValue.hi) = q11EdgeS002G021082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G021082F04.a.lo = N3.frac (212348052703) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (212348052703 : Int) * 137438953472 = (212348052703 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G021082F04AtanValue.lo = q11EdgeS002G021082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G021082F04.a.hi = N3.frac (849392210813) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (849392210813 : Int) * 549755813888 = (849392210813 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G021082F04AtanValue.hi = q11EdgeS002G021082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G021082F04_exact : edge (q11EdgeS002G021082X + frequencyEdge 4) q11EdgeS002G021082Y = q11EdgeS002G021082F04 := by
  rw [q11EdgeS002G021082F04U_exact]
  exact q11EdgeS002G021082F04AtU_exact

end Li2Lean.P0.Q11Data
end
