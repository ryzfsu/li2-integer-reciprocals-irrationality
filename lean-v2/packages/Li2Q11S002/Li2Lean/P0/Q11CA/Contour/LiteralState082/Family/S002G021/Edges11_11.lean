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
def q11EdgeS002G021082F02U : Rat := ((24603494070926571106421 : Rat) / 5030425598317546645000)
def q11EdgeS002G021082F02LogArgument : Rat := ((606129694898804170150605858862194236107429241 : Rat) / 25305181700208447147234873291750756025000000)
def q11EdgeS002G021082F02AtanArgument : Rat := ((24603494070926571106421 : Rat) / 893182176650000000000)
theorem q11EdgeS002G021082F02U_exact : q11EdgeS002G021082X + frequencyEdge 2 = q11EdgeS002G021082F02U := by
  have hBridge1 : q11EdgeS002G021082X = N3.frac (12027430075132704493921) (5030425598317546645000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027430075132704493921 : Int) * 2 + (5 : Int) * 5030425598317546645000) * (5030425598317546645000 : Int) = (24603494070926571106421 : Int) * 5030425598317546645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G021082X + frequencyEdge 2) = N3.frac (24603494070926571106421) (5030425598317546645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G021082F02U = N3.frac (24603494070926571106421) (5030425598317546645000) := rfl
  have hInt9 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24603494070926571106421 : Int) * 5030425598317546645000 = (24603494070926571106421 : Int) * 5030425598317546645000 := rfl
  have hBridge12 : (q11EdgeS002G021082X + frequencyEdge 2) = q11EdgeS002G021082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G021082F02LogArgument_exact : q11EdgeS002G021082F02U ^ 2 + q11EdgeS002G021082Y ^ 2 = q11EdgeS002G021082F02LogArgument := by
  have hBridge1 : q11EdgeS002G021082F02U = N3.frac (24603494070926571106421) (5030425598317546645000) := rfl
  have hInt2 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24603494070926571106421 : Int) * (24603494070926571106421 : Int) * (25305181700208447147234873291750756025000000 : Int) = (605331920498118938345383358862194236107429241 : Int) * 5030425598317546645000 * 5030425598317546645000 := rfl
  have hBridge6 : (q11EdgeS002G021082F02U * q11EdgeS002G021082F02U) = N3.frac (605331920498118938345383358862194236107429241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F02U ^ 2) = (q11EdgeS002G021082F02U * q11EdgeS002G021082F02U) := pow_two q11EdgeS002G021082F02U
  have hBridge8 : (q11EdgeS002G021082F02U ^ 2) = N3.frac (605331920498118938345383358862194236107429241) (25305181700208447147234873291750756025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((605331920498118938345383358862194236107429241 : Int) * 1012207268008337885889394931670030241 + (31910976027409272208900000000000000 : Int) * 25305181700208447147234873291750756025000000) * (25305181700208447147234873291750756025000000 : Int) = (606129694898804170150605858862194236107429241 : Int) * 25305181700208447147234873291750756025000000 * 1012207268008337885889394931670030241 := rfl
  have hBridge21 : ((q11EdgeS002G021082F02U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = N3.frac (606129694898804170150605858862194236107429241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G021082F02LogArgument = N3.frac (606129694898804170150605858862194236107429241) (25305181700208447147234873291750756025000000) := rfl
  have hInt23 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (606129694898804170150605858862194236107429241 : Int) * 25305181700208447147234873291750756025000000 = (606129694898804170150605858862194236107429241 : Int) * 25305181700208447147234873291750756025000000 := rfl
  have hBridge26 : ((q11EdgeS002G021082F02U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = q11EdgeS002G021082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G021082F02AtanArgument_exact : q11EdgeS002G021082F02U / q11EdgeS002G021082Y = q11EdgeS002G021082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G021082F02U = N3.frac (24603494070926571106421) (5030425598317546645000) := rfl
  have hBridge2 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (178636435330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24603494070926571106421 : Int) * 1006085119663509329 * (893182176650000000000 : Int) = (24603494070926571106421 : Int) * 5030425598317546645000 * (178636435330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G021082F02U / q11EdgeS002G021082Y) = N3.frac (24603494070926571106421) (893182176650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G021082F02AtanArgument = N3.frac (24603494070926571106421) (893182176650000000000) := rfl
  have hInt10 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24603494070926571106421 : Int) * 893182176650000000000 = (24603494070926571106421 : Int) * 893182176650000000000 := rfl
  have hBridge13 : (q11EdgeS002G021082F02U / q11EdgeS002G021082Y) = q11EdgeS002G021082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G021082F02LogK : Int := 5
def q11EdgeS002G021082F02LogDown : Rat := ((823011586343 : Rat) / 1099511627776)
def q11EdgeS002G021082F02LogUp : Rat := ((102876448293 : Rat) / 137438953472)
def q11EdgeS002G021082F02LogY : Rat := ((-276500041433 : Rat) / 1922523214119)
theorem q11EdgeS002G021082F02LogK_exact : logRed q11EdgeS002G021082F02LogArgument = q11EdgeS002G021082F02LogK := by
  have hBridge1 : q11EdgeS002G021082F02LogArgument = N3.frac (606129694898804170150605858862194236107429241) (25305181700208447147234873291750756025000000) := rfl
  have hInt2 : (25305181700208447147234873291750756025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (24223478978959078597656522915154684884361 : Int) * 606129694898804170150605858862194236107429241 + (-580219897128148954901129321297725620251563 : Int) * 25305181700208447147234873291750756025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G021082F02LogArgument.num = (606129694898804170150605858862194236107429241 : Int) ∧ q11EdgeS002G021082F02LogArgument.den = (25305181700208447147234873291750756025000000 : Nat) := N3.canonical hInt2 (24223478978959078597656522915154684884361) (-580219897128148954901129321297725620251563) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 606129694898804170150605858862194236107429241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (606129694898804170150605858862194236107429241 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 606129694898804170150605858862194236107429241 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25305181700208447147234873291750756025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25305181700208447147234873291750756025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25305181700208447147234873291750756025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (404882907203335154355757972668012096400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (606129694898804170150605858862194236107429241 : Int) * 1 * (404882907203335154355757972668012096400000000 : Int) = (606129694898804170150605858862194236107429241 : Int) * 25305181700208447147234873291750756025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G021082F02LogArgument / pow2z (4 : Int)) = N3.frac (606129694898804170150605858862194236107429241) (404882907203335154355757972668012096400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (404882907203335154355757972668012096400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404882907203335154355757972668012096399999999 rfl
  have hInt41 : (4 : Int) * 404882907203335154355757972668012096400000000 < (606129694898804170150605858862194236107429241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198857455883071893028785685914534322722287722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G021082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G021082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G021082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 606129694898804170150605858862194236107429241 : Int) - (Nat.log2 25305181700208447147234873291750756025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G021082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G021082F02LogDown_exact : rdn (q11EdgeS002G021082F02LogArgument / pow2z q11EdgeS002G021082F02LogK) = q11EdgeS002G021082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G021082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G021082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F02LogArgument = N3.frac (606129694898804170150605858862194236107429241) (25305181700208447147234873291750756025000000) := rfl
  have hInt10 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (809765814406670308711515945336024192800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (606129694898804170150605858862194236107429241 : Int) * 1 * (809765814406670308711515945336024192800000000 : Int) = (606129694898804170150605858862194236107429241 : Int) * 25305181700208447147234873291750756025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F02LogArgument / pow2z q11EdgeS002G021082F02LogK) = N3.frac (606129694898804170150605858862194236107429241) (809765814406670308711515945336024192800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (809765814406670308711515945336024192800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (823011586343 : Int) * 809765814406670308711515945336024192800000000 ≤ (606129694898804170150605858862194236107429241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 389362624887248426833156708610319848250198016 rfl
  have hInt18 : (606129694898804170150605858862194236107429241 : Int) * 1099511627776 < ((823011586343 : Int)+1) * 809765814406670308711515945336024192800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420403189519421881878359236725704344549801983 rfl
  have hBridge19 : (rdn (q11EdgeS002G021082F02LogArgument / pow2z q11EdgeS002G021082F02LogK)) = N3.frac (823011586343) 1099511627776 := root129_rdn_cert (823011586343 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082F02LogDown = N3.frac (823011586343) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823011586343 : Int) * 1099511627776 = (823011586343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G021082F02LogArgument / pow2z q11EdgeS002G021082F02LogK)) = q11EdgeS002G021082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082F02LogUp_exact : rup (q11EdgeS002G021082F02LogArgument / pow2z q11EdgeS002G021082F02LogK) = q11EdgeS002G021082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G021082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G021082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F02LogArgument = N3.frac (606129694898804170150605858862194236107429241) (25305181700208447147234873291750756025000000) := rfl
  have hInt10 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (809765814406670308711515945336024192800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (606129694898804170150605858862194236107429241 : Int) * 1 * (809765814406670308711515945336024192800000000 : Int) = (606129694898804170150605858862194236107429241 : Int) * 25305181700208447147234873291750756025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F02LogArgument / pow2z q11EdgeS002G021082F02LogK) = N3.frac (606129694898804170150605858862194236107429241) (809765814406670308711515945336024192800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (809765814406670308711515945336024192800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((823011586344 : Int)-1) * 809765814406670308711515945336024192800000000 < (606129694898804170150605858862194236107429241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389362624887248426833156708610319848250198015 rfl
  have hInt18 : (606129694898804170150605858862194236107429241 : Int) * 1099511627776 ≤ (823011586344 : Int) * 809765814406670308711515945336024192800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 420403189519421881878359236725704344549801984 rfl
  have hBridge19 : (rup (q11EdgeS002G021082F02LogArgument / pow2z q11EdgeS002G021082F02LogK)) = N3.frac (823011586344) 1099511627776 := root129_rup_cert (823011586344 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082F02LogUp = N3.frac (102876448293) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823011586344 : Int) * 137438953472 = (102876448293 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G021082F02LogArgument / pow2z q11EdgeS002G021082F02LogK)) = q11EdgeS002G021082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082F02LogY_exact : logCoordinate q11EdgeS002G021082F02LogDown = q11EdgeS002G021082F02LogY := by
  have hBridge1 : q11EdgeS002G021082F02LogDown = N3.frac (823011586343) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((823011586343 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-276500041433 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G021082F02LogDown - (1 : Rat)) = N3.frac (-276500041433) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((823011586343 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1922523214119 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G021082F02LogDown + (1 : Rat)) = N3.frac (1922523214119) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-276500041433 : Int) * 1099511627776 * (1922523214119 : Int) = (-276500041433 : Int) * 1099511627776 * (1922523214119 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G021082F02LogDown - (1 : Rat)) / (q11EdgeS002G021082F02LogDown + (1 : Rat))) = N3.frac (-276500041433) (1922523214119) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G021082F02LogDown = ((q11EdgeS002G021082F02LogDown - (1 : Rat)) / (q11EdgeS002G021082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G021082F02LogDown = N3.frac (-276500041433) (1922523214119) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G021082F02LogY = N3.frac (-276500041433) (1922523214119) := rfl
  have hInt23 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-276500041433 : Int) * 1922523214119 = (-276500041433 : Int) * 1922523214119 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G021082F02LogDown = q11EdgeS002G021082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G021082F02LogH0 : Rat := ((1157673956309626366295236948638950721013693602895665518030052871239006176743608294786896577131986770910326853450108704811732 : Rat) / 1149647435650219755425179616869253120443553346476546778363029606404045695461850800156274620598077752603592961583294025911335)
def q11EdgeS002G021082F02LogH1 : Rat := ((104987338553010413655476601774675305974792871123334348960721277399139707922038110402728301004661373 : Rat) / 311043757636892088151600392584177592756790788253091130322017715499985801363823407700887869772003735)
def q11EdgeS002G021082F02LogH2 : Rat := ((17083677929044455798851654364461361101239034652293765043511395460845768352 : Rat) / 84154686180079743964492280248829124271219535407446393683585777680259952135)
def q11EdgeS002G021082F02LogH3 : Rat := ((4628207334595611610818438195835139701627039604855 : Rat) / 31875951357523132305486945559390373221122608155149)
def q11EdgeS002G021082F02LogH4 : Rat := ((139209161795633030237876 : Rat) / 1232031836275483440315387)
def q11EdgeS002G021082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082F02LogP1 : Rat := ((76452272912450716693489 : Rat) / 3696095508826450320946161)
def q11EdgeS002G021082F02LogP2 : Rat := ((5844950033479845591057433708477725657174993121 : Rat) / 13661122010367056702351548096881588523338260637921)
def q11EdgeS002G021082F02LogP3 : Rat := ((446859715119239108731841324400211011403586016684223410820153440489169 : Rat) / 50492811708047846378695368149297474562731721244467836210151466608155971281)
def q11EdgeS002G021082F02LogP4 : Rat := ((34163440893876048095802355109781647823918776046202946291159174145150324392431033586397320641 : Rat) / 186626254582135252890960235550506555654074472951854678193210629299991480818294044620532721863202241)
def q11EdgeS002G021082F02LogP5 : Rat := ((2611872706846990891638214273412118632358848975513286514016227883223368020559158059240498346827834482159120450006449 : Rat) / 689788461390131853255107770121551872266132007885928067017817763842427417277110480093764772358846651562155776949976415546801)
def q11EdgeS002G021082F02LogP6 : Rat := ((199683604996447533303747216344565554964967710909932375062371030949161887648816740835443449747945035105516083943522228438800876422006310561 : Rat) / 2549524034184373673644752062584389891730989301499120869010442694097815319260873678534643846431349327976417690775348618647330044565781296736496780961)
theorem q11EdgeS002G021082F02LogH6_exact : hsum (q11EdgeS002G021082F02LogY ^ 2) 6 0 = q11EdgeS002G021082F02LogH6 := by
  have hBridge1 : q11EdgeS002G021082F02LogY = N3.frac (-276500041433) (1922523214119) := rfl
  have hInt2 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276500041433 : Int) * (-276500041433 : Int) * (3696095508826450320946161 : Int) = (76452272912450716693489 : Int) * 1922523214119 * 1922523214119 := rfl
  have hBridge6 : (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) = N3.frac (76452272912450716693489) (3696095508826450320946161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F02LogY ^ 2) = (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) := pow_two q11EdgeS002G021082F02LogY
  have hBridge8 : (q11EdgeS002G021082F02LogY ^ 2) = N3.frac (76452272912450716693489) (3696095508826450320946161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G021082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G021082F02LogH5_exact : hsum (q11EdgeS002G021082F02LogY ^ 2) 5 1 = q11EdgeS002G021082F02LogH5 := by
  have hBridge1 : q11EdgeS002G021082F02LogY = N3.frac (-276500041433) (1922523214119) := rfl
  have hInt2 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276500041433 : Int) * (-276500041433 : Int) * (3696095508826450320946161 : Int) = (76452272912450716693489 : Int) * 1922523214119 * 1922523214119 := rfl
  have hBridge6 : (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) = N3.frac (76452272912450716693489) (3696095508826450320946161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F02LogY ^ 2) = (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) := pow_two q11EdgeS002G021082F02LogY
  have hBridge8 : (q11EdgeS002G021082F02LogY ^ 2) = N3.frac (76452272912450716693489) (3696095508826450320946161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76452272912450716693489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3696095508826450320946161 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G021082F02LogY ^ 2) * q11EdgeS002G021082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082F02LogY ^ 2) * q11EdgeS002G021082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082F02LogY ^ 2) * q11EdgeS002G021082F02LogH6)) = q11EdgeS002G021082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F02LogY ^ 2) 5 0 q11EdgeS002G021082F02LogH6 q11EdgeS002G021082F02LogH5 q11EdgeS002G021082F02LogH6_exact hBridge32
theorem q11EdgeS002G021082F02LogH4_exact : hsum (q11EdgeS002G021082F02LogY ^ 2) 4 2 = q11EdgeS002G021082F02LogH4 := by
  have hBridge1 : q11EdgeS002G021082F02LogY = N3.frac (-276500041433) (1922523214119) := rfl
  have hInt2 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276500041433 : Int) * (-276500041433 : Int) * (3696095508826450320946161 : Int) = (76452272912450716693489 : Int) * 1922523214119 * 1922523214119 := rfl
  have hBridge6 : (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) = N3.frac (76452272912450716693489) (3696095508826450320946161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F02LogY ^ 2) = (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) := pow_two q11EdgeS002G021082F02LogY
  have hBridge8 : (q11EdgeS002G021082F02LogY ^ 2) = N3.frac (76452272912450716693489) (3696095508826450320946161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F02LogH4 = N3.frac (139209161795633030237876) (1232031836275483440315387) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76452272912450716693489 : Int) * (1 : Int) * (3696095508826450320946161 : Int) = (6950206628404610608499 : Int) * 3696095508826450320946161 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G021082F02LogY ^ 2) * q11EdgeS002G021082F02LogH5) = N3.frac (6950206628404610608499) (3696095508826450320946161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1232031836275483440315387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3696095508826450320946161 + (6950206628404610608499 : Int) * 9) * (1232031836275483440315387 : Int) = (139209161795633030237876 : Int) * 9 * 3696095508826450320946161 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082F02LogY ^ 2) * q11EdgeS002G021082F02LogH5)) = N3.frac (139209161795633030237876) (1232031836275483440315387) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1232031836275483440315387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1232031836275483440315387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (139209161795633030237876 : Int) * 1232031836275483440315387 = (139209161795633030237876 : Int) * 1232031836275483440315387 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082F02LogY ^ 2) * q11EdgeS002G021082F02LogH5)) = q11EdgeS002G021082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F02LogY ^ 2) 4 1 q11EdgeS002G021082F02LogH5 q11EdgeS002G021082F02LogH4 q11EdgeS002G021082F02LogH5_exact hBridge32
theorem q11EdgeS002G021082F02LogH3_exact : hsum (q11EdgeS002G021082F02LogY ^ 2) 3 3 = q11EdgeS002G021082F02LogH3 := by
  have hBridge1 : q11EdgeS002G021082F02LogY = N3.frac (-276500041433) (1922523214119) := rfl
  have hInt2 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276500041433 : Int) * (-276500041433 : Int) * (3696095508826450320946161 : Int) = (76452272912450716693489 : Int) * 1922523214119 * 1922523214119 := rfl
  have hBridge6 : (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) = N3.frac (76452272912450716693489) (3696095508826450320946161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F02LogY ^ 2) = (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) := pow_two q11EdgeS002G021082F02LogY
  have hBridge8 : (q11EdgeS002G021082F02LogY ^ 2) = N3.frac (76452272912450716693489) (3696095508826450320946161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F02LogH3 = N3.frac (4628207334595611610818438195835139701627039604855) (31875951357523132305486945559390373221122608155149) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F02LogH4 = N3.frac (139209161795633030237876) (1232031836275483440315387) := rfl
  have hInt19 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1232031836275483440315387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4553707336789018900783849365627196174446086879307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76452272912450716693489 : Int) * (139209161795633030237876 : Int) * (4553707336789018900783849365627196174446086879307 : Int) = (10642856829513244290655547172563361025850389364 : Int) * 3696095508826450320946161 * 1232031836275483440315387 := rfl
  have hBridge23 : ((q11EdgeS002G021082F02LogY ^ 2) * q11EdgeS002G021082F02LogH4) = N3.frac (10642856829513244290655547172563361025850389364) (4553707336789018900783849365627196174446086879307) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4553707336789018900783849365627196174446086879307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31875951357523132305486945559390373221122608155149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4553707336789018900783849365627196174446086879307 + (10642856829513244290655547172563361025850389364 : Int) * 7) * (31875951357523132305486945559390373221122608155149 : Int) = (4628207334595611610818438195835139701627039604855 : Int) * 7 * 4553707336789018900783849365627196174446086879307 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082F02LogY ^ 2) * q11EdgeS002G021082F02LogH4)) = N3.frac (4628207334595611610818438195835139701627039604855) (31875951357523132305486945559390373221122608155149) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31875951357523132305486945559390373221122608155149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31875951357523132305486945559390373221122608155149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4628207334595611610818438195835139701627039604855 : Int) * 31875951357523132305486945559390373221122608155149 = (4628207334595611610818438195835139701627039604855 : Int) * 31875951357523132305486945559390373221122608155149 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082F02LogY ^ 2) * q11EdgeS002G021082F02LogH4)) = q11EdgeS002G021082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F02LogY ^ 2) 3 2 q11EdgeS002G021082F02LogH4 q11EdgeS002G021082F02LogH3 q11EdgeS002G021082F02LogH4_exact hBridge32
theorem q11EdgeS002G021082F02LogH2_exact : hsum (q11EdgeS002G021082F02LogY ^ 2) 2 4 = q11EdgeS002G021082F02LogH2 := by
  have hBridge1 : q11EdgeS002G021082F02LogY = N3.frac (-276500041433) (1922523214119) := rfl
  have hInt2 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276500041433 : Int) * (-276500041433 : Int) * (3696095508826450320946161 : Int) = (76452272912450716693489 : Int) * 1922523214119 * 1922523214119 := rfl
  have hBridge6 : (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) = N3.frac (76452272912450716693489) (3696095508826450320946161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F02LogY ^ 2) = (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) := pow_two q11EdgeS002G021082F02LogY
  have hBridge8 : (q11EdgeS002G021082F02LogY ^ 2) = N3.frac (76452272912450716693489) (3696095508826450320946161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F02LogH2 = N3.frac (17083677929044455798851654364461361101239034652293765043511395460845768352) (84154686180079743964492280248829124271219535407446393683585777680259952135) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F02LogH3 = N3.frac (4628207334595611610818438195835139701627039604855) (31875951357523132305486945559390373221122608155149) := rfl
  have hInt19 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31875951357523132305486945559390373221122608155149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16830937236015948792898456049765824854243907081489278736717155536051990427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76452272912450716693489 : Int) * (4628207334595611610818438195835139701627039604855 : Int) * (16830937236015948792898456049765824854243907081489278736717155536051990427 : Int) = (50548138605701401190639662939107249399025514160897261358847984958755585 : Int) * 3696095508826450320946161 * 31875951357523132305486945559390373221122608155149 := rfl
  have hBridge23 : ((q11EdgeS002G021082F02LogY ^ 2) * q11EdgeS002G021082F02LogH3) = N3.frac (50548138605701401190639662939107249399025514160897261358847984958755585) (16830937236015948792898456049765824854243907081489278736717155536051990427) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16830937236015948792898456049765824854243907081489278736717155536051990427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84154686180079743964492280248829124271219535407446393683585777680259952135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16830937236015948792898456049765824854243907081489278736717155536051990427 + (50548138605701401190639662939107249399025514160897261358847984958755585 : Int) * 5) * (84154686180079743964492280248829124271219535407446393683585777680259952135 : Int) = (17083677929044455798851654364461361101239034652293765043511395460845768352 : Int) * 5 * 16830937236015948792898456049765824854243907081489278736717155536051990427 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082F02LogY ^ 2) * q11EdgeS002G021082F02LogH3)) = N3.frac (17083677929044455798851654364461361101239034652293765043511395460845768352) (84154686180079743964492280248829124271219535407446393683585777680259952135) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84154686180079743964492280248829124271219535407446393683585777680259952135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84154686180079743964492280248829124271219535407446393683585777680259952135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17083677929044455798851654364461361101239034652293765043511395460845768352 : Int) * 84154686180079743964492280248829124271219535407446393683585777680259952135 = (17083677929044455798851654364461361101239034652293765043511395460845768352 : Int) * 84154686180079743964492280248829124271219535407446393683585777680259952135 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082F02LogY ^ 2) * q11EdgeS002G021082F02LogH3)) = q11EdgeS002G021082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F02LogY ^ 2) 2 3 q11EdgeS002G021082F02LogH3 q11EdgeS002G021082F02LogH2 q11EdgeS002G021082F02LogH3_exact hBridge32
theorem q11EdgeS002G021082F02LogH1_exact : hsum (q11EdgeS002G021082F02LogY ^ 2) 1 5 = q11EdgeS002G021082F02LogH1 := by
  have hBridge1 : q11EdgeS002G021082F02LogY = N3.frac (-276500041433) (1922523214119) := rfl
  have hInt2 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276500041433 : Int) * (-276500041433 : Int) * (3696095508826450320946161 : Int) = (76452272912450716693489 : Int) * 1922523214119 * 1922523214119 := rfl
  have hBridge6 : (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) = N3.frac (76452272912450716693489) (3696095508826450320946161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F02LogY ^ 2) = (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) := pow_two q11EdgeS002G021082F02LogY
  have hBridge8 : (q11EdgeS002G021082F02LogY ^ 2) = N3.frac (76452272912450716693489) (3696095508826450320946161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F02LogH1 = N3.frac (104987338553010413655476601774675305974792871123334348960721277399139707922038110402728301004661373) (311043757636892088151600392584177592756790788253091130322017715499985801363823407700887869772003735) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F02LogH2 = N3.frac (17083677929044455798851654364461361101239034652293765043511395460845768352) (84154686180079743964492280248829124271219535407446393683585777680259952135) := rfl
  have hInt19 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84154686180079743964492280248829124271219535407446393683585777680259952135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (311043757636892088151600392584177592756790788253091130322017715499985801363823407700887869772003735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76452272912450716693489 : Int) * (17083677929044455798851654364461361101239034652293765043511395460845768352 : Int) * (311043757636892088151600392584177592756790788253091130322017715499985801363823407700887869772003735 : Int) = (1306086007379717604943137579949441722529275038970638853382038899144440800763641169099011080660128 : Int) * 3696095508826450320946161 * 84154686180079743964492280248829124271219535407446393683585777680259952135 := rfl
  have hBridge23 : ((q11EdgeS002G021082F02LogY ^ 2) * q11EdgeS002G021082F02LogH2) = N3.frac (1306086007379717604943137579949441722529275038970638853382038899144440800763641169099011080660128) (311043757636892088151600392584177592756790788253091130322017715499985801363823407700887869772003735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (311043757636892088151600392584177592756790788253091130322017715499985801363823407700887869772003735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (311043757636892088151600392584177592756790788253091130322017715499985801363823407700887869772003735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 311043757636892088151600392584177592756790788253091130322017715499985801363823407700887869772003735 + (1306086007379717604943137579949441722529275038970638853382038899144440800763641169099011080660128 : Int) * 3) * (311043757636892088151600392584177592756790788253091130322017715499985801363823407700887869772003735 : Int) = (104987338553010413655476601774675305974792871123334348960721277399139707922038110402728301004661373 : Int) * 3 * 311043757636892088151600392584177592756790788253091130322017715499985801363823407700887869772003735 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082F02LogY ^ 2) * q11EdgeS002G021082F02LogH2)) = N3.frac (104987338553010413655476601774675305974792871123334348960721277399139707922038110402728301004661373) (311043757636892088151600392584177592756790788253091130322017715499985801363823407700887869772003735) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (311043757636892088151600392584177592756790788253091130322017715499985801363823407700887869772003735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (311043757636892088151600392584177592756790788253091130322017715499985801363823407700887869772003735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (104987338553010413655476601774675305974792871123334348960721277399139707922038110402728301004661373 : Int) * 311043757636892088151600392584177592756790788253091130322017715499985801363823407700887869772003735 = (104987338553010413655476601774675305974792871123334348960721277399139707922038110402728301004661373 : Int) * 311043757636892088151600392584177592756790788253091130322017715499985801363823407700887869772003735 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082F02LogY ^ 2) * q11EdgeS002G021082F02LogH2)) = q11EdgeS002G021082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F02LogY ^ 2) 1 4 q11EdgeS002G021082F02LogH2 q11EdgeS002G021082F02LogH1 q11EdgeS002G021082F02LogH2_exact hBridge32
theorem q11EdgeS002G021082F02LogH0_exact : hsum (q11EdgeS002G021082F02LogY ^ 2) 0 6 = q11EdgeS002G021082F02LogH0 := by
  have hBridge1 : q11EdgeS002G021082F02LogY = N3.frac (-276500041433) (1922523214119) := rfl
  have hInt2 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276500041433 : Int) * (-276500041433 : Int) * (3696095508826450320946161 : Int) = (76452272912450716693489 : Int) * 1922523214119 * 1922523214119 := rfl
  have hBridge6 : (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) = N3.frac (76452272912450716693489) (3696095508826450320946161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F02LogY ^ 2) = (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) := pow_two q11EdgeS002G021082F02LogY
  have hBridge8 : (q11EdgeS002G021082F02LogY ^ 2) = N3.frac (76452272912450716693489) (3696095508826450320946161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F02LogH0 = N3.frac (1157673956309626366295236948638950721013693602895665518030052871239006176743608294786896577131986770910326853450108704811732) (1149647435650219755425179616869253120443553346476546778363029606404045695461850800156274620598077752603592961583294025911335) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F02LogH1 = N3.frac (104987338553010413655476601774675305974792871123334348960721277399139707922038110402728301004661373) (311043757636892088151600392584177592756790788253091130322017715499985801363823407700887869772003735) := rfl
  have hInt19 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (311043757636892088151600392584177592756790788253091130322017715499985801363823407700887869772003735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1149647435650219755425179616869253120443553346476546778363029606404045695461850800156274620598077752603592961583294025911335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76452272912450716693489 : Int) * (104987338553010413655476601774675305974792871123334348960721277399139707922038110402728301004661373 : Int) * (1149647435650219755425179616869253120443553346476546778363029606404045695461850800156274620598077752603592961583294025911335 : Int) = (8026520659406610870057331769697600570140256419118739667023264834960481281757494630621956533909018306733891866814678900397 : Int) * 3696095508826450320946161 * 311043757636892088151600392584177592756790788253091130322017715499985801363823407700887869772003735 := rfl
  have hBridge23 : ((q11EdgeS002G021082F02LogY ^ 2) * q11EdgeS002G021082F02LogH1) = N3.frac (8026520659406610870057331769697600570140256419118739667023264834960481281757494630621956533909018306733891866814678900397) (1149647435650219755425179616869253120443553346476546778363029606404045695461850800156274620598077752603592961583294025911335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1149647435650219755425179616869253120443553346476546778363029606404045695461850800156274620598077752603592961583294025911335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1149647435650219755425179616869253120443553346476546778363029606404045695461850800156274620598077752603592961583294025911335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1149647435650219755425179616869253120443553346476546778363029606404045695461850800156274620598077752603592961583294025911335 + (8026520659406610870057331769697600570140256419118739667023264834960481281757494630621956533909018306733891866814678900397 : Int) * 1) * (1149647435650219755425179616869253120443553346476546778363029606404045695461850800156274620598077752603592961583294025911335 : Int) = (1157673956309626366295236948638950721013693602895665518030052871239006176743608294786896577131986770910326853450108704811732 : Int) * 1 * 1149647435650219755425179616869253120443553346476546778363029606404045695461850800156274620598077752603592961583294025911335 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082F02LogY ^ 2) * q11EdgeS002G021082F02LogH1)) = N3.frac (1157673956309626366295236948638950721013693602895665518030052871239006176743608294786896577131986770910326853450108704811732) (1149647435650219755425179616869253120443553346476546778363029606404045695461850800156274620598077752603592961583294025911335) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1149647435650219755425179616869253120443553346476546778363029606404045695461850800156274620598077752603592961583294025911335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1149647435650219755425179616869253120443553346476546778363029606404045695461850800156274620598077752603592961583294025911335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1157673956309626366295236948638950721013693602895665518030052871239006176743608294786896577131986770910326853450108704811732 : Int) * 1149647435650219755425179616869253120443553346476546778363029606404045695461850800156274620598077752603592961583294025911335 = (1157673956309626366295236948638950721013693602895665518030052871239006176743608294786896577131986770910326853450108704811732 : Int) * 1149647435650219755425179616869253120443553346476546778363029606404045695461850800156274620598077752603592961583294025911335 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082F02LogY ^ 2) * q11EdgeS002G021082F02LogH1)) = q11EdgeS002G021082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F02LogY ^ 2) 0 5 q11EdgeS002G021082F02LogH1 q11EdgeS002G021082F02LogH0 q11EdgeS002G021082F02LogH1_exact hBridge32
theorem q11EdgeS002G021082F02LogP0_exact : (q11EdgeS002G021082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G021082F02LogP0 := by
  have hBridge1 : q11EdgeS002G021082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G021082F02LogP1_exact : (q11EdgeS002G021082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G021082F02LogP1 := by
  have hBridge1 : q11EdgeS002G021082F02LogP1 = N3.frac (76452272912450716693489) (3696095508826450320946161) := rfl
  have hBridge2 : q11EdgeS002G021082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082F02LogY = N3.frac (-276500041433) (1922523214119) := rfl
  have hInt4 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276500041433 : Int) * (-276500041433 : Int) * (3696095508826450320946161 : Int) = (76452272912450716693489 : Int) * 1922523214119 * 1922523214119 := rfl
  have hBridge8 : (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) = N3.frac (76452272912450716693489) (3696095508826450320946161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F02LogY ^ 2) = (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) := pow_two q11EdgeS002G021082F02LogY
  have hBridge10 : (q11EdgeS002G021082F02LogY ^ 2) = N3.frac (76452272912450716693489) (3696095508826450320946161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (76452272912450716693489 : Int) * (3696095508826450320946161 : Int) = (76452272912450716693489 : Int) * 1 * 3696095508826450320946161 := rfl
  have hBridge15 : (q11EdgeS002G021082F02LogP0 * (q11EdgeS002G021082F02LogY ^ 2)) = N3.frac (76452272912450716693489) (3696095508826450320946161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76452272912450716693489 : Int) * 3696095508826450320946161 = (76452272912450716693489 : Int) * 3696095508826450320946161 := rfl
  have hBridge19 : (q11EdgeS002G021082F02LogP0 * (q11EdgeS002G021082F02LogY ^ 2)) = q11EdgeS002G021082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F02LogY ^ 2) 0 q11EdgeS002G021082F02LogP0 q11EdgeS002G021082F02LogP1 q11EdgeS002G021082F02LogP0_exact hBridge19
theorem q11EdgeS002G021082F02LogP2_exact : (q11EdgeS002G021082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G021082F02LogP2 := by
  have hBridge1 : q11EdgeS002G021082F02LogP2 = N3.frac (5844950033479845591057433708477725657174993121) (13661122010367056702351548096881588523338260637921) := rfl
  have hBridge2 : q11EdgeS002G021082F02LogP1 = N3.frac (76452272912450716693489) (3696095508826450320946161) := rfl
  have hBridge3 : q11EdgeS002G021082F02LogY = N3.frac (-276500041433) (1922523214119) := rfl
  have hInt4 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276500041433 : Int) * (-276500041433 : Int) * (3696095508826450320946161 : Int) = (76452272912450716693489 : Int) * 1922523214119 * 1922523214119 := rfl
  have hBridge8 : (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) = N3.frac (76452272912450716693489) (3696095508826450320946161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F02LogY ^ 2) = (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) := pow_two q11EdgeS002G021082F02LogY
  have hBridge10 : (q11EdgeS002G021082F02LogY ^ 2) = N3.frac (76452272912450716693489) (3696095508826450320946161) := hBridge9.trans hBridge8
  have hInt11 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13661122010367056702351548096881588523338260637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76452272912450716693489 : Int) * (76452272912450716693489 : Int) * (13661122010367056702351548096881588523338260637921 : Int) = (5844950033479845591057433708477725657174993121 : Int) * 3696095508826450320946161 * 3696095508826450320946161 := rfl
  have hBridge15 : (q11EdgeS002G021082F02LogP1 * (q11EdgeS002G021082F02LogY ^ 2)) = N3.frac (5844950033479845591057433708477725657174993121) (13661122010367056702351548096881588523338260637921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13661122010367056702351548096881588523338260637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13661122010367056702351548096881588523338260637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5844950033479845591057433708477725657174993121 : Int) * 13661122010367056702351548096881588523338260637921 = (5844950033479845591057433708477725657174993121 : Int) * 13661122010367056702351548096881588523338260637921 := rfl
  have hBridge19 : (q11EdgeS002G021082F02LogP1 * (q11EdgeS002G021082F02LogY ^ 2)) = q11EdgeS002G021082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F02LogY ^ 2) 1 q11EdgeS002G021082F02LogP1 q11EdgeS002G021082F02LogP2 q11EdgeS002G021082F02LogP1_exact hBridge19
theorem q11EdgeS002G021082F02LogP3_exact : (q11EdgeS002G021082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G021082F02LogP3 := by
  have hBridge1 : q11EdgeS002G021082F02LogP3 = N3.frac (446859715119239108731841324400211011403586016684223410820153440489169) (50492811708047846378695368149297474562731721244467836210151466608155971281) := rfl
  have hBridge2 : q11EdgeS002G021082F02LogP2 = N3.frac (5844950033479845591057433708477725657174993121) (13661122010367056702351548096881588523338260637921) := rfl
  have hBridge3 : q11EdgeS002G021082F02LogY = N3.frac (-276500041433) (1922523214119) := rfl
  have hInt4 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276500041433 : Int) * (-276500041433 : Int) * (3696095508826450320946161 : Int) = (76452272912450716693489 : Int) * 1922523214119 * 1922523214119 := rfl
  have hBridge8 : (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) = N3.frac (76452272912450716693489) (3696095508826450320946161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F02LogY ^ 2) = (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) := pow_two q11EdgeS002G021082F02LogY
  have hBridge10 : (q11EdgeS002G021082F02LogY ^ 2) = N3.frac (76452272912450716693489) (3696095508826450320946161) := hBridge9.trans hBridge8
  have hInt11 : (13661122010367056702351548096881588523338260637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50492811708047846378695368149297474562731721244467836210151466608155971281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5844950033479845591057433708477725657174993121 : Int) * (76452272912450716693489 : Int) * (50492811708047846378695368149297474562731721244467836210151466608155971281 : Int) = (446859715119239108731841324400211011403586016684223410820153440489169 : Int) * 13661122010367056702351548096881588523338260637921 * 3696095508826450320946161 := rfl
  have hBridge15 : (q11EdgeS002G021082F02LogP2 * (q11EdgeS002G021082F02LogY ^ 2)) = N3.frac (446859715119239108731841324400211011403586016684223410820153440489169) (50492811708047846378695368149297474562731721244467836210151466608155971281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50492811708047846378695368149297474562731721244467836210151466608155971281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50492811708047846378695368149297474562731721244467836210151466608155971281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (446859715119239108731841324400211011403586016684223410820153440489169 : Int) * 50492811708047846378695368149297474562731721244467836210151466608155971281 = (446859715119239108731841324400211011403586016684223410820153440489169 : Int) * 50492811708047846378695368149297474562731721244467836210151466608155971281 := rfl
  have hBridge19 : (q11EdgeS002G021082F02LogP2 * (q11EdgeS002G021082F02LogY ^ 2)) = q11EdgeS002G021082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F02LogY ^ 2) 2 q11EdgeS002G021082F02LogP2 q11EdgeS002G021082F02LogP3 q11EdgeS002G021082F02LogP2_exact hBridge19
theorem q11EdgeS002G021082F02LogP4_exact : (q11EdgeS002G021082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G021082F02LogP4 := by
  have hBridge1 : q11EdgeS002G021082F02LogP4 = N3.frac (34163440893876048095802355109781647823918776046202946291159174145150324392431033586397320641) (186626254582135252890960235550506555654074472951854678193210629299991480818294044620532721863202241) := rfl
  have hBridge2 : q11EdgeS002G021082F02LogP3 = N3.frac (446859715119239108731841324400211011403586016684223410820153440489169) (50492811708047846378695368149297474562731721244467836210151466608155971281) := rfl
  have hBridge3 : q11EdgeS002G021082F02LogY = N3.frac (-276500041433) (1922523214119) := rfl
  have hInt4 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276500041433 : Int) * (-276500041433 : Int) * (3696095508826450320946161 : Int) = (76452272912450716693489 : Int) * 1922523214119 * 1922523214119 := rfl
  have hBridge8 : (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) = N3.frac (76452272912450716693489) (3696095508826450320946161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F02LogY ^ 2) = (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) := pow_two q11EdgeS002G021082F02LogY
  have hBridge10 : (q11EdgeS002G021082F02LogY ^ 2) = N3.frac (76452272912450716693489) (3696095508826450320946161) := hBridge9.trans hBridge8
  have hInt11 : (50492811708047846378695368149297474562731721244467836210151466608155971281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (186626254582135252890960235550506555654074472951854678193210629299991480818294044620532721863202241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (446859715119239108731841324400211011403586016684223410820153440489169 : Int) * (76452272912450716693489 : Int) * (186626254582135252890960235550506555654074472951854678193210629299991480818294044620532721863202241 : Int) = (34163440893876048095802355109781647823918776046202946291159174145150324392431033586397320641 : Int) * 50492811708047846378695368149297474562731721244467836210151466608155971281 * 3696095508826450320946161 := rfl
  have hBridge15 : (q11EdgeS002G021082F02LogP3 * (q11EdgeS002G021082F02LogY ^ 2)) = N3.frac (34163440893876048095802355109781647823918776046202946291159174145150324392431033586397320641) (186626254582135252890960235550506555654074472951854678193210629299991480818294044620532721863202241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (186626254582135252890960235550506555654074472951854678193210629299991480818294044620532721863202241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (186626254582135252890960235550506555654074472951854678193210629299991480818294044620532721863202241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34163440893876048095802355109781647823918776046202946291159174145150324392431033586397320641 : Int) * 186626254582135252890960235550506555654074472951854678193210629299991480818294044620532721863202241 = (34163440893876048095802355109781647823918776046202946291159174145150324392431033586397320641 : Int) * 186626254582135252890960235550506555654074472951854678193210629299991480818294044620532721863202241 := rfl
  have hBridge19 : (q11EdgeS002G021082F02LogP3 * (q11EdgeS002G021082F02LogY ^ 2)) = q11EdgeS002G021082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F02LogY ^ 2) 3 q11EdgeS002G021082F02LogP3 q11EdgeS002G021082F02LogP4 q11EdgeS002G021082F02LogP3_exact hBridge19
theorem q11EdgeS002G021082F02LogP5_exact : (q11EdgeS002G021082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G021082F02LogP5 := by
  have hBridge1 : q11EdgeS002G021082F02LogP5 = N3.frac (2611872706846990891638214273412118632358848975513286514016227883223368020559158059240498346827834482159120450006449) (689788461390131853255107770121551872266132007885928067017817763842427417277110480093764772358846651562155776949976415546801) := rfl
  have hBridge2 : q11EdgeS002G021082F02LogP4 = N3.frac (34163440893876048095802355109781647823918776046202946291159174145150324392431033586397320641) (186626254582135252890960235550506555654074472951854678193210629299991480818294044620532721863202241) := rfl
  have hBridge3 : q11EdgeS002G021082F02LogY = N3.frac (-276500041433) (1922523214119) := rfl
  have hInt4 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276500041433 : Int) * (-276500041433 : Int) * (3696095508826450320946161 : Int) = (76452272912450716693489 : Int) * 1922523214119 * 1922523214119 := rfl
  have hBridge8 : (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) = N3.frac (76452272912450716693489) (3696095508826450320946161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F02LogY ^ 2) = (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) := pow_two q11EdgeS002G021082F02LogY
  have hBridge10 : (q11EdgeS002G021082F02LogY ^ 2) = N3.frac (76452272912450716693489) (3696095508826450320946161) := hBridge9.trans hBridge8
  have hInt11 : (186626254582135252890960235550506555654074472951854678193210629299991480818294044620532721863202241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (689788461390131853255107770121551872266132007885928067017817763842427417277110480093764772358846651562155776949976415546801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34163440893876048095802355109781647823918776046202946291159174145150324392431033586397320641 : Int) * (76452272912450716693489 : Int) * (689788461390131853255107770121551872266132007885928067017817763842427417277110480093764772358846651562155776949976415546801 : Int) = (2611872706846990891638214273412118632358848975513286514016227883223368020559158059240498346827834482159120450006449 : Int) * 186626254582135252890960235550506555654074472951854678193210629299991480818294044620532721863202241 * 3696095508826450320946161 := rfl
  have hBridge15 : (q11EdgeS002G021082F02LogP4 * (q11EdgeS002G021082F02LogY ^ 2)) = N3.frac (2611872706846990891638214273412118632358848975513286514016227883223368020559158059240498346827834482159120450006449) (689788461390131853255107770121551872266132007885928067017817763842427417277110480093764772358846651562155776949976415546801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (689788461390131853255107770121551872266132007885928067017817763842427417277110480093764772358846651562155776949976415546801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (689788461390131853255107770121551872266132007885928067017817763842427417277110480093764772358846651562155776949976415546801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2611872706846990891638214273412118632358848975513286514016227883223368020559158059240498346827834482159120450006449 : Int) * 689788461390131853255107770121551872266132007885928067017817763842427417277110480093764772358846651562155776949976415546801 = (2611872706846990891638214273412118632358848975513286514016227883223368020559158059240498346827834482159120450006449 : Int) * 689788461390131853255107770121551872266132007885928067017817763842427417277110480093764772358846651562155776949976415546801 := rfl
  have hBridge19 : (q11EdgeS002G021082F02LogP4 * (q11EdgeS002G021082F02LogY ^ 2)) = q11EdgeS002G021082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F02LogY ^ 2) 4 q11EdgeS002G021082F02LogP4 q11EdgeS002G021082F02LogP5 q11EdgeS002G021082F02LogP4_exact hBridge19
theorem q11EdgeS002G021082F02LogP6_exact : (q11EdgeS002G021082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G021082F02LogP6 := by
  have hBridge1 : q11EdgeS002G021082F02LogP6 = N3.frac (199683604996447533303747216344565554964967710909932375062371030949161887648816740835443449747945035105516083943522228438800876422006310561) (2549524034184373673644752062584389891730989301499120869010442694097815319260873678534643846431349327976417690775348618647330044565781296736496780961) := rfl
  have hBridge2 : q11EdgeS002G021082F02LogP5 = N3.frac (2611872706846990891638214273412118632358848975513286514016227883223368020559158059240498346827834482159120450006449) (689788461390131853255107770121551872266132007885928067017817763842427417277110480093764772358846651562155776949976415546801) := rfl
  have hBridge3 : q11EdgeS002G021082F02LogY = N3.frac (-276500041433) (1922523214119) := rfl
  have hInt4 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276500041433 : Int) * (-276500041433 : Int) * (3696095508826450320946161 : Int) = (76452272912450716693489 : Int) * 1922523214119 * 1922523214119 := rfl
  have hBridge8 : (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) = N3.frac (76452272912450716693489) (3696095508826450320946161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F02LogY ^ 2) = (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) := pow_two q11EdgeS002G021082F02LogY
  have hBridge10 : (q11EdgeS002G021082F02LogY ^ 2) = N3.frac (76452272912450716693489) (3696095508826450320946161) := hBridge9.trans hBridge8
  have hInt11 : (689788461390131853255107770121551872266132007885928067017817763842427417277110480093764772358846651562155776949976415546801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2549524034184373673644752062584389891730989301499120869010442694097815319260873678534643846431349327976417690775348618647330044565781296736496780961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2611872706846990891638214273412118632358848975513286514016227883223368020559158059240498346827834482159120450006449 : Int) * (76452272912450716693489 : Int) * (2549524034184373673644752062584389891730989301499120869010442694097815319260873678534643846431349327976417690775348618647330044565781296736496780961 : Int) = (199683604996447533303747216344565554964967710909932375062371030949161887648816740835443449747945035105516083943522228438800876422006310561 : Int) * 689788461390131853255107770121551872266132007885928067017817763842427417277110480093764772358846651562155776949976415546801 * 3696095508826450320946161 := rfl
  have hBridge15 : (q11EdgeS002G021082F02LogP5 * (q11EdgeS002G021082F02LogY ^ 2)) = N3.frac (199683604996447533303747216344565554964967710909932375062371030949161887648816740835443449747945035105516083943522228438800876422006310561) (2549524034184373673644752062584389891730989301499120869010442694097815319260873678534643846431349327976417690775348618647330044565781296736496780961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2549524034184373673644752062584389891730989301499120869010442694097815319260873678534643846431349327976417690775348618647330044565781296736496780961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2549524034184373673644752062584389891730989301499120869010442694097815319260873678534643846431349327976417690775348618647330044565781296736496780961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (199683604996447533303747216344565554964967710909932375062371030949161887648816740835443449747945035105516083943522228438800876422006310561 : Int) * 2549524034184373673644752062584389891730989301499120869010442694097815319260873678534643846431349327976417690775348618647330044565781296736496780961 = (199683604996447533303747216344565554964967710909932375062371030949161887648816740835443449747945035105516083943522228438800876422006310561 : Int) * 2549524034184373673644752062584389891730989301499120869010442694097815319260873678534643846431349327976417690775348618647330044565781296736496780961 := rfl
  have hBridge19 : (q11EdgeS002G021082F02LogP5 * (q11EdgeS002G021082F02LogY ^ 2)) = q11EdgeS002G021082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F02LogY ^ 2) 5 q11EdgeS002G021082F02LogP5 q11EdgeS002G021082F02LogP6 q11EdgeS002G021082F02LogP5_exact hBridge19
def q11EdgeS002G021082F02LogPositive : QI := ⟨((3492142164099 : Rat) / 1099511627776), ((436517770519 : Rat) / 137438953472)⟩
theorem q11EdgeS002G021082F02LogPositive_exact : logPos q11EdgeS002G021082F02LogArgument q11EdgeS002G021082F02LogK = q11EdgeS002G021082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G021082F02LogArgument q11EdgeS002G021082F02LogK q11EdgeS002G021082F02LogDown q11EdgeS002G021082F02LogUp q11EdgeS002G021082F02LogY q11EdgeS002G021082F02LogH0 q11EdgeS002G021082F02LogP6 q11EdgeS002G021082F02LogPositive
    q11EdgeS002G021082F02LogDown_exact q11EdgeS002G021082F02LogUp_exact q11EdgeS002G021082F02LogY_exact q11EdgeS002G021082F02LogH0_exact q11EdgeS002G021082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F02LogDown = N3.frac (823011586343) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G021082F02LogUp = N3.frac (102876448293) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G021082F02LogY = N3.frac (-276500041433) (1922523214119) := rfl
  have hBridge7 : q11EdgeS002G021082F02LogH0 = N3.frac (1157673956309626366295236948638950721013693602895665518030052871239006176743608294786896577131986770910326853450108704811732) (1149647435650219755425179616869253120443553346476546778363029606404045695461850800156274620598077752603592961583294025911335) := rfl
  have hBridge8 : q11EdgeS002G021082F02LogP6 = N3.frac (199683604996447533303747216344565554964967710909932375062371030949161887648816740835443449747945035105516083943522228438800876422006310561) (2549524034184373673644752062584389891730989301499120869010442694097815319260873678534643846431349327976417690775348618647330044565781296736496780961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (823011586343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823011586342 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G021082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1922523214119 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1922523214118 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-276500041433 : Int) * 1 < (0 : Int) * 1922523214119 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276500041432 rfl
  have hBridge16 : q11EdgeS002G021082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G021082F02LogY) = N3.frac (276500041433) (1922523214119) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-276500041433) (1922523214119))
  have hInt18 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1149647435650219755425179616869253120443553346476546778363029606404045695461850800156274620598077752603592961583294025911335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2210223883089926708848686404446361501302110406581329136190546404306261436204264052464873031077443723008527661010720521830471032314138865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-276500041433 : Int) * (1157673956309626366295236948638950721013693602895665518030052871239006176743608294786896577131986770910326853450108704811732 : Int) * (2210223883089926708848686404446361501302110406581329136190546404306261436204264052464873031077443723008527661010720521830471032314138865 : Int) = (-320096896885516722057382251009222367317931504961018564511419027436765821915350614526499381482480222466313254106527575878797864464491956 : Int) * 1922523214119 * 1149647435650219755425179616869253120443553346476546778363029606404045695461850800156274620598077752603592961583294025911335 := rfl
  have hBridge22 : (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogH0) = N3.frac (-320096896885516722057382251009222367317931504961018564511419027436765821915350614526499381482480222466313254106527575878797864464491956) (2210223883089926708848686404446361501302110406581329136190546404306261436204264052464873031077443723008527661010720521830471032314138865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2210223883089926708848686404446361501302110406581329136190546404306261436204264052464873031077443723008527661010720521830471032314138865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2210223883089926708848686404446361501302110406581329136190546404306261436204264052464873031077443723008527661010720521830471032314138865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-320096896885516722057382251009222367317931504961018564511419027436765821915350614526499381482480222466313254106527575878797864464491956 : Int) * (2210223883089926708848686404446361501302110406581329136190546404306261436204264052464873031077443723008527661010720521830471032314138865 : Int) = (-640193793771033444114764502018444734635863009922037129022838054873531643830701229052998762964960444932626508213055151757595728928983912 : Int) * 1 * 2210223883089926708848686404446361501302110406581329136190546404306261436204264052464873031077443723008527661010720521830471032314138865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogH0)) = N3.frac (-640193793771033444114764502018444734635863009922037129022838054873531643830701229052998762964960444932626508213055151757595728928983912) (2210223883089926708848686404446361501302110406581329136190546404306261436204264052464873031077443723008527661010720521830471032314138865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2549524034184373673644752062584389891730989301499120869010442694097815319260873678534643846431349327976417690775348618647330044565781296736496780961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4901519140673781303700436296756595896327315972433692598142824671231993418561490991896470265732142758103293225105075083494591775416401368326265476745438845588359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (276500041433 : Int) * (199683604996447533303747216344565554964967710909932375062371030949161887648816740835443449747945035105516083943522228438800876422006310561 : Int) * (4901519140673781303700436296756595896327315972433692598142824671231993418561490991896470265732142758103293225105075083494591775416401368326265476745438845588359 : Int) = (55212525055008548776296752693430790752198210930103467835973686016662187251522319794424136890235255613281836737231802195284933235521457663103965473913 : Int) * 1922523214119 * 2549524034184373673644752062584389891730989301499120869010442694097815319260873678534643846431349327976417690775348618647330044565781296736496780961 := rfl
  have hBridge32 : ((-q11EdgeS002G021082F02LogY) * q11EdgeS002G021082F02LogP6) = N3.frac (55212525055008548776296752693430790752198210930103467835973686016662187251522319794424136890235255613281836737231802195284933235521457663103965473913) (4901519140673781303700436296756595896327315972433692598142824671231993418561490991896470265732142758103293225105075083494591775416401368326265476745438845588359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1922523214119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-276500041433 : Int) * (-276500041433 : Int) * (3696095508826450320946161 : Int) = (76452272912450716693489 : Int) * 1922523214119 * 1922523214119 := rfl
  have hBridge37 : (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) = N3.frac (76452272912450716693489) (3696095508826450320946161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G021082F02LogY ^ 2) = (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogY) := pow_two q11EdgeS002G021082F02LogY
  have hBridge39 : (q11EdgeS002G021082F02LogY ^ 2) = N3.frac (76452272912450716693489) (3696095508826450320946161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3696095508826450320946161 - (76452272912450716693489 : Int) * 1) * (3696095508826450320946161 : Int) = (3619643235913999604252672 : Int) * 1 * 3696095508826450320946161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G021082F02LogY ^ 2)) = N3.frac (3619643235913999604252672) (3696095508826450320946161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4901519140673781303700436296756595896327315972433692598142824671231993418561490991896470265732142758103293225105075083494591775416401368326265476745438845588359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3696095508826450320946161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4800133156969216717670375627853340175709000700212271760614275376934563891966339826482921823247808148436299190094984578291713872109978275145022706732732533178368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3619643235913999604252672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (55212525055008548776296752693430790752198210930103467835973686016662187251522319794424136890235255613281836737231802195284933235521457663103965473913 : Int) * 3696095508826450320946161 * (4800133156969216717670375627853340175709000700212271760614275376934563891966339826482921823247808148436299190094984578291713872109978275145022706732732533178368 : Int) = (55212525055008548776296752693430790752198210930103467835973686016662187251522319794424136890235255613281836737231802195284933235521457663103965473913 : Int) * 4901519140673781303700436296756595896327315972433692598142824671231993418561490991896470265732142758103293225105075083494591775416401368326265476745438845588359 * (3619643235913999604252672 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G021082F02LogY) * q11EdgeS002G021082F02LogP6) / ((1 : Rat) - (q11EdgeS002G021082F02LogY ^ 2))) = N3.frac (55212525055008548776296752693430790752198210930103467835973686016662187251522319794424136890235255613281836737231802195284933235521457663103965473913) (4800133156969216717670375627853340175709000700212271760614275376934563891966339826482921823247808148436299190094984578291713872109978275145022706732732533178368) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4800133156969216717670375627853340175709000700212271760614275376934563891966339826482921823247808148436299190094984578291713872109978275145022706732732533178368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2400066578484608358835187813926670087854500350106135880307137688467281945983169913241460911623904074218149595047492289145856936054989137572511353366366266589184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (55212525055008548776296752693430790752198210930103467835973686016662187251522319794424136890235255613281836737231802195284933235521457663103965473913 : Int) * (2400066578484608358835187813926670087854500350106135880307137688467281945983169913241460911623904074218149595047492289145856936054989137572511353366366266589184 : Int) = (55212525055008548776296752693430790752198210930103467835973686016662187251522319794424136890235255613281836737231802195284933235521457663103965473913 : Int) * 1 * 4800133156969216717670375627853340175709000700212271760614275376934563891966339826482921823247808148436299190094984578291713872109978275145022706732732533178368 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G021082F02LogY) * q11EdgeS002G021082F02LogP6) / ((1 : Rat) - (q11EdgeS002G021082F02LogY ^ 2)))) = N3.frac (55212525055008548776296752693430790752198210930103467835973686016662187251522319794424136890235255613281836737231802195284933235521457663103965473913) (2400066578484608358835187813926670087854500350106135880307137688467281945983169913241460911623904074218149595047492289145856936054989137572511353366366266589184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G021082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G021082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G021082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G021082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((102876448293 : Int) * 1099511627776 - (823011586343 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G021082F02LogUp - q11EdgeS002G021082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (823011586343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (823011586343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (823011586343 : Int) = (1 : Int) * 1099511627776 * (823011586343 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G021082F02LogUp - q11EdgeS002G021082F02LogDown) / q11EdgeS002G021082F02LogDown) = N3.frac (1) (823011586343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2210223883089926708848686404446361501302110406581329136190546404306261436204264052464873031077443723008527661010720521830471032314138865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2400066578484608358835187813926670087854500350106135880307137688467281945983169913241460911623904074218149595047492289145856936054989137572511353366366266589184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (12000332892423041794175939069633350439272501750530679401535688442336409729915849566207304558119520371090747975237461445729284680274945687862556766831831332945920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-640193793771033444114764502018444734635863009922037129022838054873531643830701229052998762964960444932626508213055151757595728928983912 : Int) * 2400066578484608358835187813926670087854500350106135880307137688467281945983169913241460911623904074218149595047492289145856936054989137572511353366366266589184 - (55212525055008548776296752693430790752198210930103467835973686016662187251522319794424136890235255613281836737231802195284933235521457663103965473913 : Int) * 2210223883089926708848686404446361501302110406581329136190546404306261436204264052464873031077443723008527661010720521830471032314138865) * (12000332892423041794175939069633350439272501750530679401535688442336409729915849566207304558119520371090747975237461445729284680274945687862556766831831332945920 : Int) = (-3475909703222227453925791505182342928570483748748152926765378405779962604671146814145022673076469767230248158888945092891056263230177492226677069880992433888861 : Int) * 2210223883089926708848686404446361501302110406581329136190546404306261436204264052464873031077443723008527661010720521830471032314138865 * 2400066578484608358835187813926670087854500350106135880307137688467281945983169913241460911623904074218149595047492289145856936054989137572511353366366266589184 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082F02LogY) * q11EdgeS002G021082F02LogP6) / ((1 : Rat) - (q11EdgeS002G021082F02LogY ^ 2))))) = N3.frac (-3475909703222227453925791505182342928570483748748152926765378405779962604671146814145022673076469767230248158888945092891056263230177492226677069880992433888861) (12000332892423041794175939069633350439272501750530679401535688442336409729915849566207304558119520371090747975237461445729284680274945687862556766831831332945920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G021082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (12000332892423041794175939069633350439272501750530679401535688442336409729915849566207304558119520371090747975237461445729284680274945687862556766831831332945920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (228888185356579624064940244095484741960001025210012043028558510634163088415448180507799235498800666257681807999371746935449308019160188443423400246273638400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3475909703222227453925791505182342928570483748748152926765378405779962604671146814145022673076469767230248158888945092891056263230177492226677069880992433888861 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 12000332892423041794175939069633350439272501750530679401535688442336409729915849566207304558119520371090747975237461445729284680274945687862556766831831332945920) * (228888185356579624064940244095484741960001025210012043028558510634163088415448180507799235498800666257681807999371746935449308019160188443423400246273638400000000000000000000 : Int) = (726968285514770451586232853053272336588076077521954270018200860352727121781699667922442598530652243870720400353127551047141272562240332914770928990008562666102434066463348439 : Int) * 12000332892423041794175939069633350439272501750530679401535688442336409729915849566207304558119520371090747975237461445729284680274945687862556766831831332945920 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082F02LogY) * q11EdgeS002G021082F02LogP6) / ((1 : Rat) - (q11EdgeS002G021082F02LogY ^ 2))))) + ((q11EdgeS002G021082F02LogK : Rat) * L2.lo)) = N3.frac (726968285514770451586232853053272336588076077521954270018200860352727121781699667922442598530652243870720400353127551047141272562240332914770928990008562666102434066463348439) (228888185356579624064940244095484741960001025210012043028558510634163088415448180507799235498800666257681807999371746935449308019160188443423400246273638400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2210223883089926708848686404446361501302110406581329136190546404306261436204264052464873031077443723008527661010720521830471032314138865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2400066578484608358835187813926670087854500350106135880307137688467281945983169913241460911623904074218149595047492289145856936054989137572511353366366266589184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (12000332892423041794175939069633350439272501750530679401535688442336409729915849566207304558119520371090747975237461445729284680274945687862556766831831332945920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-640193793771033444114764502018444734635863009922037129022838054873531643830701229052998762964960444932626508213055151757595728928983912 : Int) * 2400066578484608358835187813926670087854500350106135880307137688467281945983169913241460911623904074218149595047492289145856936054989137572511353366366266589184 + (55212525055008548776296752693430790752198210930103467835973686016662187251522319794424136890235255613281836737231802195284933235521457663103965473913 : Int) * 2210223883089926708848686404446361501302110406581329136190546404306261436204264052464873031077443723008527661010720521830471032314138865) * (12000332892423041794175939069633350439272501750530679401535688442336409729915849566207304558119520371090747975237461445729284680274945687862556766831831332945920 : Int) = (-3475909702670102203375706017419375401636175841226170817464343727420225744504524941629799475132228398327895602756126725518738241277328159871462493249952779149731 : Int) * 2210223883089926708848686404446361501302110406581329136190546404306261436204264052464873031077443723008527661010720521830471032314138865 * 2400066578484608358835187813926670087854500350106135880307137688467281945983169913241460911623904074218149595047492289145856936054989137572511353366366266589184 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082F02LogY) * q11EdgeS002G021082F02LogP6) / ((1 : Rat) - (q11EdgeS002G021082F02LogY ^ 2))))) = N3.frac (-3475909702670102203375706017419375401636175841226170817464343727420225744504524941629799475132228398327895602756126725518738241277328159871462493249952779149731) (12000332892423041794175939069633350439272501750530679401535688442336409729915849566207304558119520371090747975237461445729284680274945687862556766831831332945920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12000332892423041794175939069633350439272501750530679401535688442336409729915849566207304558119520371090747975237461445729284680274945687862556766831831332945920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (823011586343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (12000332892423041794175939069633350439272501750530679401535688442336409729915849566207304558119520371090747975237461445729284680274945687862556766831831332945920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3475909702670102203375706017419375401636175841226170817464343727420225744504524941629799475132228398327895602756126725518738241277328159871462493249952779149731 : Int) * 823011586343 + (1 : Int) * 12000332892423041794175939069633350439272501750530679401535688442336409729915849566207304558119520371090747975237461445729284680274945687862556766831831332945920) * (12000332892423041794175939069633350439272501750530679401535688442336409729915849566207304558119520371090747975237461445729284680274945687862556766831831332945920 : Int) = (-3475909702655521202219032436401966855967582763515907482124237889129050842492315093663299679449281749459128863658113886043816125775261583784323289732137648464291 : Int) * 12000332892423041794175939069633350439272501750530679401535688442336409729915849566207304558119520371090747975237461445729284680274945687862556766831831332945920 * 823011586343 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082F02LogY) * q11EdgeS002G021082F02LogP6) / ((1 : Rat) - (q11EdgeS002G021082F02LogY ^ 2))))) + ((q11EdgeS002G021082F02LogUp - q11EdgeS002G021082F02LogDown) / q11EdgeS002G021082F02LogDown)) = N3.frac (-3475909702655521202219032436401966855967582763515907482124237889129050842492315093663299679449281749459128863658113886043816125775261583784323289732137648464291) (12000332892423041794175939069633350439272501750530679401535688442336409729915849566207304558119520371090747975237461445729284680274945687862556766831831332945920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G021082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12000332892423041794175939069633350439272501750530679401535688442336409729915849566207304558119520371090747975237461445729284680274945687862556766831831332945920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (228888185356579624064940244095484741960001025210012043028558510634163088415448180507799235498800666257681807999371746935449308019160188443423400246273638400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3475909702655521202219032436401966855967582763515907482124237889129050842492315093663299679449281749459128863658113886043816125775261583784323289732137648464291 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 12000332892423041794175939069633350439272501750530679401535688442336409729915849566207304558119520371090747975237461445729284680274945687862556766831831332945920) * (228888185356579624064940244095484741960001025210012043028558510634163088415448180507799235498800666257681807999371746935449308019160188443423400246273638400000000000000000000 : Int) = (726968285525579515531369128025091094247488093066472019744257970670025346406076158757506629030621101933505659943685198918210110249372275962694974620467957385491067486151747881 : Int) * 12000332892423041794175939069633350439272501750530679401535688442336409729915849566207304558119520371090747975237461445729284680274945687862556766831831332945920 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082F02LogY) * q11EdgeS002G021082F02LogP6) / ((1 : Rat) - (q11EdgeS002G021082F02LogY ^ 2))))) + ((q11EdgeS002G021082F02LogUp - q11EdgeS002G021082F02LogDown) / q11EdgeS002G021082F02LogDown)) + ((q11EdgeS002G021082F02LogK : Rat) * L2.hi)) = N3.frac (726968285525579515531369128025091094247488093066472019744257970670025346406076158757506629030621101933505659943685198918210110249372275962694974620467957385491067486151747881) (228888185356579624064940244095484741960001025210012043028558510634163088415448180507799235498800666257681807999371746935449308019160188443423400246273638400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (228888185356579624064940244095484741960001025210012043028558510634163088415448180507799235498800666257681807999371746935449308019160188443423400246273638400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3492142164099 : Int) * 228888185356579624064940244095484741960001025210012043028558510634163088415448180507799235498800666257681807999371746935449308019160188443423400246273638400000000000000000000 ≤ (726968285514770451586232853053272336588076077521954270018200860352727121781699667922442598530652243870720400353127551047141272562240332914770928990008562666102434066463348439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54170943817202163648684862753918915138991900743237726920066730111301343865502629761212105158709728168616888836716141398859289078691647808949214473801856372831213608358641664 rfl
  have hInt115 : (726968285514770451586232853053272336588076077521954270018200860352727121781699667922442598530652243870720400353127551047141272562240332914770928990008562666102434066463348439 : Int) * 1099511627776 < ((3492142164099 : Int)+1) * 228888185356579624064940244095484741960001025210012043028558510634163088415448180507799235498800666257681807999371746935449308019160188443423400246273638400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174717241539377460416255381341565826821009124466774316108491780522861744549945550746587130340090938089064919162655605536590018940468540634474185772471782027168786391641358335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082F02LogY) * q11EdgeS002G021082F02LogP6) / ((1 : Rat) - (q11EdgeS002G021082F02LogY ^ 2))))) + ((q11EdgeS002G021082F02LogK : Rat) * L2.lo))) = N3.frac (3492142164099) 1099511627776 := root129_rdn_cert (3492142164099 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (228888185356579624064940244095484741960001025210012043028558510634163088415448180507799235498800666257681807999371746935449308019160188443423400246273638400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3492142164152 : Int)-1) * 228888185356579624064940244095484741960001025210012043028558510634163088415448180507799235498800666257681807999371746935449308019160188443423400246273638400000000000000000000 < (726968285525579515531369128025091094247488093066472019744257970670025346406076158757506629030621101933505659943685198918210110249372275962694974620467957385491067486151747881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36676798326719764681362931138885351624664584044242936746398984317902353390194955563722105141997863521917563154104003082272981591056037508641656254267738406576650785868742655 rfl
  have hInt119 : (726968285525579515531369128025091094247488093066472019744257970670025346406076158757506629030621101933505659943685198918210110249372275962694974620467957385491067486151747881 : Int) * 1099511627776 ≤ (3492142164152 : Int) * 228888185356579624064940244095484741960001025210012043028558510634163088415448180507799235498800666257681807999371746935449308019160188443423400246273638400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192211387029859859383577312956599390335336441165769106282159526316260735025253224944077130356802802735764244845267743853176326428104150934781743992005899993423349214131257344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082F02LogY) * q11EdgeS002G021082F02LogP6) / ((1 : Rat) - (q11EdgeS002G021082F02LogY ^ 2))))) + ((q11EdgeS002G021082F02LogUp - q11EdgeS002G021082F02LogDown) / q11EdgeS002G021082F02LogDown)) + ((q11EdgeS002G021082F02LogK : Rat) * L2.hi))) = N3.frac (3492142164152) 1099511627776 := root129_rup_cert (3492142164152 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G021082F02LogPositive.lo = N3.frac (3492142164099) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G021082F02LogPositive.hi = N3.frac (436517770519) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3492142164099 : Int) * 1099511627776 = (3492142164099 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082F02LogY) * q11EdgeS002G021082F02LogP6) / ((1 : Rat) - (q11EdgeS002G021082F02LogY ^ 2))))) + ((q11EdgeS002G021082F02LogK : Rat) * L2.lo))) = q11EdgeS002G021082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3492142164152 : Int) * 137438953472 = (436517770519 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G021082F02LogY * q11EdgeS002G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082F02LogY) * q11EdgeS002G021082F02LogP6) / ((1 : Rat) - (q11EdgeS002G021082F02LogY ^ 2))))) + ((q11EdgeS002G021082F02LogUp - q11EdgeS002G021082F02LogDown) / q11EdgeS002G021082F02LogDown)) + ((q11EdgeS002G021082F02LogK : Rat) * L2.hi))) = q11EdgeS002G021082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G021082F02LogValue : QI := ⟨((3492142164099 : Rat) / 1099511627776), ((436517770519 : Rat) / 137438953472)⟩
theorem q11EdgeS002G021082F02LogValue_exact : logI q11EdgeS002G021082F02LogArgument = q11EdgeS002G021082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G021082F02LogArgument q11EdgeS002G021082F02LogK q11EdgeS002G021082F02LogPositive q11EdgeS002G021082F02LogValue q11EdgeS002G021082F02LogK_exact q11EdgeS002G021082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F02LogArgument = N3.frac (606129694898804170150605858862194236107429241) (25305181700208447147234873291750756025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25305181700208447147234873291750756025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25305181700208447147234873291750756024999999 rfl
  have hInt7 : (0 : Int) * 25305181700208447147234873291750756025000000 < (606129694898804170150605858862194236107429241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 606129694898804170150605858862194236107429240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G021082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082F02LogPositive.lo = N3.frac (3492142164099) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G021082F02LogPositive.hi = N3.frac (436517770519) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G021082F02LogValue.lo = N3.frac (3492142164099) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G021082F02LogValue.hi = N3.frac (436517770519) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3492142164099 : Int) * 1099511627776 = (3492142164099 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G021082F02LogPositive.lo = q11EdgeS002G021082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (436517770519 : Int) * 137438953472 = (436517770519 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G021082F02LogPositive.hi = q11EdgeS002G021082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G021082F02AtanMagnitude : Rat := ((24603494070926571106421 : Rat) / 893182176650000000000)
def q11EdgeS002G021082F02AtanReduced : Rat := ((893182176650000000000 : Rat) / 24603494070926571106421)
def q11EdgeS002G021082F02AtanRatio : Rat := ((893182176650000000000 : Rat) / 24603494070926571106421)
def q11EdgeS002G021082F02AtanDown : Rat := ((39915639059 : Rat) / 1099511627776)
def q11EdgeS002G021082F02AtanUp : Rat := ((9978909765 : Rat) / 274877906944)
def q11EdgeS002G021082F02AtanIndex : Nat := 0
theorem q11EdgeS002G021082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G021082F02AtanArgument = q11EdgeS002G021082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G021082F02AtanArgument = N3.frac (24603494070926571106421) (893182176650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (0 : Int) * 893182176650000000000 ≤ (24603494070926571106421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24603494070926571106421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G021082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G021082F02AtanMagnitude = N3.frac (24603494070926571106421) (893182176650000000000) := rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24603494070926571106421 : Int) * 893182176650000000000 = (24603494070926571106421 : Int) * 893182176650000000000 := rfl
  have hBridge11 : q11EdgeS002G021082F02AtanArgument = q11EdgeS002G021082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G021082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G021082F02AtanMagnitude = q11EdgeS002G021082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G021082F02AtanMagnitude = N3.frac (24603494070926571106421) (893182176650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (1 : Int) * 893182176650000000000 < (24603494070926571106421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23710311894276571106420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G021082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24603494070926571106421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24603494070926571106421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 893182176650000000000 * (24603494070926571106421 : Int) = (893182176650000000000 : Int) * 1 * (24603494070926571106421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G021082F02AtanMagnitude) = N3.frac (893182176650000000000) (24603494070926571106421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G021082F02AtanReduced = N3.frac (893182176650000000000) (24603494070926571106421) := rfl
  have hInt14 : (24603494070926571106421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24603494070926571106421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (893182176650000000000 : Int) * 24603494070926571106421 = (893182176650000000000 : Int) * 24603494070926571106421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G021082F02AtanMagnitude) = q11EdgeS002G021082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G021082F02AtanIndex_exact : atIdx q11EdgeS002G021082F02AtanReduced = q11EdgeS002G021082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G021082F02AtanReduced = N3.frac (893182176650000000000) (24603494070926571106421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24603494070926571106421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24603494070926571106420 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (893182176650000000000 : Int) * 8 < (1 : Int) * 24603494070926571106421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17458036657726571106420 rfl
  have hBridge13 : q11EdgeS002G021082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G021082F02AtanIndex]
theorem q11EdgeS002G021082F02AtanRatio_exact : (q11EdgeS002G021082F02AtanReduced - (q11EdgeS002G021082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G021082F02AtanReduced * ((q11EdgeS002G021082F02AtanIndex : Rat) / 4)) = q11EdgeS002G021082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G021082F02AtanReduced = N3.frac (893182176650000000000) (24603494070926571106421) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G021082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G021082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G021082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G021082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24603494070926571106421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24603494070926571106421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((893182176650000000000 : Int) * 1 - (0 : Int) * 24603494070926571106421) * (24603494070926571106421 : Int) = (893182176650000000000 : Int) * 24603494070926571106421 * 1 := rfl
  have hBridge16 : (q11EdgeS002G021082F02AtanReduced - ((q11EdgeS002G021082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (893182176650000000000) (24603494070926571106421) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24603494070926571106421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (893182176650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24603494070926571106421 * 1 := rfl
  have hBridge22 : (q11EdgeS002G021082F02AtanReduced * ((q11EdgeS002G021082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G021082F02AtanReduced * ((q11EdgeS002G021082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24603494070926571106421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24603494070926571106421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (893182176650000000000 : Int) * 1 * (24603494070926571106421 : Int) = (893182176650000000000 : Int) * 24603494070926571106421 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082F02AtanReduced - ((q11EdgeS002G021082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082F02AtanReduced * ((q11EdgeS002G021082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (893182176650000000000) (24603494070926571106421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G021082F02AtanRatio = N3.frac (893182176650000000000) (24603494070926571106421) := rfl
  have hInt35 : (24603494070926571106421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24603494070926571106421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (893182176650000000000 : Int) * 24603494070926571106421 = (893182176650000000000 : Int) * 24603494070926571106421 := rfl
  have hBridge38 : ((q11EdgeS002G021082F02AtanReduced - ((q11EdgeS002G021082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082F02AtanReduced * ((q11EdgeS002G021082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G021082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G021082F02AtanDown_exact : rdn q11EdgeS002G021082F02AtanRatio = q11EdgeS002G021082F02AtanDown := by
  have hBridge1 : q11EdgeS002G021082F02AtanRatio = N3.frac (893182176650000000000) (24603494070926571106421) := rfl
  have hInt2 : 0 < (24603494070926571106421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (39915639059 : Int) * 24603494070926571106421 ≤ (893182176650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23600720654001086702161 rfl
  have hInt4 : (893182176650000000000 : Int) * 1099511627776 < ((39915639059 : Int)+1) * 24603494070926571106421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002773416925484404259 rfl
  have hBridge5 : (rdn q11EdgeS002G021082F02AtanRatio) = N3.frac (39915639059) 1099511627776 := root129_rdn_cert (39915639059 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082F02AtanDown = N3.frac (39915639059) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39915639059 : Int) * 1099511627776 = (39915639059 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G021082F02AtanRatio) = q11EdgeS002G021082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G021082F02AtanUp_exact : rup q11EdgeS002G021082F02AtanRatio = q11EdgeS002G021082F02AtanUp := by
  have hBridge1 : q11EdgeS002G021082F02AtanRatio = N3.frac (893182176650000000000) (24603494070926571106421) := rfl
  have hInt2 : 0 < (24603494070926571106421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((39915639060 : Int)-1) * 24603494070926571106421 < (893182176650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23600720654001086702160 rfl
  have hInt4 : (893182176650000000000 : Int) * 1099511627776 ≤ (39915639060 : Int) * 24603494070926571106421 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1002773416925484404260 rfl
  have hBridge5 : (rup q11EdgeS002G021082F02AtanRatio) = N3.frac (39915639060) 1099511627776 := root129_rup_cert (39915639060 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082F02AtanUp = N3.frac (9978909765) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39915639060 : Int) * 274877906944 = (9978909765 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G021082F02AtanRatio) = q11EdgeS002G021082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G021082F02AtanH0 : Rat := ((8943568261130873098050529188965808002026598067670831305120221675358189725320719138432385571326486421049944613064279169217133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G021082F02AtanH1 : Rat := ((2465116035801057092874003005870035916057229858106177805941437041672145472619908368759452872260725147 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G021082F02AtanH2 : Rat := ((1223273564098041642471298855181389732588629076989456324935510418723837678493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G021082F02AtanH3 : Rat := ((144540509930524725717769829725662838440401529559855 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G021082F02AtanH4 : Rat := ((13283844691587525624118607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G021082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082F02AtanP1 : Rat := ((1593258241488366405481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G021082F02AtanP2 : Rat := ((2538471824070601681558803383844432506841361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G021082F02AtanP3 : Rat := ((4044441154486492655108178374196615366993012303166426412667899641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G021082F02AtanP4 : Rat := ((6443839201600327734733070175528828113581035849369004346644994600858911192069220332321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G021082F02AtanP5 : Rat := ((10266699914775537140047434950995762681677808902445469301821898763965846850253537911013437835594807055851401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G021082F02AtanP6 : Rat := ((16357504252104033547113164980621410749515396743157521770091572153501190720518619690634550476407423756198072472101526114447928881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G021082F02AtanH6_exact : hsum (-q11EdgeS002G021082F02AtanDown ^ 2) 6 0 = q11EdgeS002G021082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G021082F02AtanDown = N3.frac (39915639059) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39915639059 : Int) * (39915639059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1593258241488366405481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F02AtanDown ^ 2) = (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) := pow_two q11EdgeS002G021082F02AtanDown
  have hBridge8 : (q11EdgeS002G021082F02AtanDown ^ 2) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F02AtanDown ^ 2)) = N3.frac (-1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G021082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G021082F02AtanH5_exact : hsum (-q11EdgeS002G021082F02AtanDown ^ 2) 5 1 = q11EdgeS002G021082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G021082F02AtanDown = N3.frac (39915639059) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39915639059 : Int) * (39915639059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1593258241488366405481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F02AtanDown ^ 2) = (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) := pow_two q11EdgeS002G021082F02AtanDown
  have hBridge8 : (q11EdgeS002G021082F02AtanDown ^ 2) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F02AtanDown ^ 2)) = N3.frac (-1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1593258241488366405481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F02AtanDown ^ 2)) * q11EdgeS002G021082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082F02AtanDown ^ 2)) * q11EdgeS002G021082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082F02AtanDown ^ 2)) * q11EdgeS002G021082F02AtanH6)) = q11EdgeS002G021082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F02AtanDown ^ 2) 5 0 q11EdgeS002G021082F02AtanH6 q11EdgeS002G021082F02AtanH5 q11EdgeS002G021082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b237742801733fa8 : q11EdgeS002G021082F02AtanH4 = N3.frac (13283844691587525624118607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G021082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F02AtanH4_exact : hsum (-q11EdgeS002G021082F02AtanDown ^ 2) 4 2 = q11EdgeS002G021082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G021082F02AtanDown = N3.frac (39915639059) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39915639059 : Int) * (39915639059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1593258241488366405481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F02AtanDown ^ 2) = (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) := pow_two q11EdgeS002G021082F02AtanDown
  have hBridge8 : (q11EdgeS002G021082F02AtanDown ^ 2) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F02AtanDown ^ 2)) = N3.frac (-1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F02AtanH4 = N3.frac (13283844691587525624118607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b237742801733fa8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1593258241488366405481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1593258241488366405481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F02AtanDown ^ 2)) * q11EdgeS002G021082F02AtanH5) = N3.frac (-1593258241488366405481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1593258241488366405481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13283844691587525624118607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082F02AtanDown ^ 2)) * q11EdgeS002G021082F02AtanH5)) = N3.frac (13283844691587525624118607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13283844691587525624118607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13283844691587525624118607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082F02AtanDown ^ 2)) * q11EdgeS002G021082F02AtanH5)) = q11EdgeS002G021082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F02AtanDown ^ 2) 4 1 q11EdgeS002G021082F02AtanH5 q11EdgeS002G021082F02AtanH4 q11EdgeS002G021082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_000fafe57fed4ac5 : q11EdgeS002G021082F02AtanH3 = N3.frac (144540509930524725717769829725662838440401529559855) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G021082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F02AtanH3_exact : hsum (-q11EdgeS002G021082F02AtanDown ^ 2) 3 3 = q11EdgeS002G021082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G021082F02AtanDown = N3.frac (39915639059) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39915639059 : Int) * (39915639059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1593258241488366405481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F02AtanDown ^ 2) = (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) := pow_two q11EdgeS002G021082F02AtanDown
  have hBridge8 : (q11EdgeS002G021082F02AtanDown ^ 2) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F02AtanDown ^ 2)) = N3.frac (-1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F02AtanH3 = N3.frac (144540509930524725717769829725662838440401529559855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_000fafe57fed4ac5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F02AtanH4 = N3.frac (13283844691587525624118607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b237742801733fa8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1593258241488366405481 : Int) * (13283844691587525624118607 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-21164595033523312056424101892740072219398884967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F02AtanDown ^ 2)) * q11EdgeS002G021082F02AtanH4) = N3.frac (-21164595033523312056424101892740072219398884967) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-21164595033523312056424101892740072219398884967 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144540509930524725717769829725662838440401529559855 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082F02AtanDown ^ 2)) * q11EdgeS002G021082F02AtanH4)) = N3.frac (144540509930524725717769829725662838440401529559855) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144540509930524725717769829725662838440401529559855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144540509930524725717769829725662838440401529559855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082F02AtanDown ^ 2)) * q11EdgeS002G021082F02AtanH4)) = q11EdgeS002G021082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F02AtanDown ^ 2) 3 2 q11EdgeS002G021082F02AtanH4 q11EdgeS002G021082F02AtanH3 q11EdgeS002G021082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1488ae72b8a6047d : q11EdgeS002G021082F02AtanH2 = N3.frac (1223273564098041642471298855181389732588629076989456324935510418723837678493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G021082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F02AtanH2_exact : hsum (-q11EdgeS002G021082F02AtanDown ^ 2) 2 4 = q11EdgeS002G021082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G021082F02AtanDown = N3.frac (39915639059) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39915639059 : Int) * (39915639059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1593258241488366405481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F02AtanDown ^ 2) = (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) := pow_two q11EdgeS002G021082F02AtanDown
  have hBridge8 : (q11EdgeS002G021082F02AtanDown ^ 2) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F02AtanDown ^ 2)) = N3.frac (-1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F02AtanH2 = N3.frac (1223273564098041642471298855181389732588629076989456324935510418723837678493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1488ae72b8a6047d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F02AtanH3 = N3.frac (144540509930524725717769829725662838440401529559855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_000fafe57fed4ac5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1593258241488366405481 : Int) * (144540509930524725717769829725662838440401529559855 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-230290358675739585985262566690559775963452709069522608552535754389565255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F02AtanDown ^ 2)) * q11EdgeS002G021082F02AtanH3) = N3.frac (-230290358675739585985262566690559775963452709069522608552535754389565255) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-230290358675739585985262566690559775963452709069522608552535754389565255 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223273564098041642471298855181389732588629076989456324935510418723837678493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082F02AtanDown ^ 2)) * q11EdgeS002G021082F02AtanH3)) = N3.frac (1223273564098041642471298855181389732588629076989456324935510418723837678493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223273564098041642471298855181389732588629076989456324935510418723837678493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223273564098041642471298855181389732588629076989456324935510418723837678493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082F02AtanDown ^ 2)) * q11EdgeS002G021082F02AtanH3)) = q11EdgeS002G021082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F02AtanDown ^ 2) 2 3 q11EdgeS002G021082F02AtanH3 q11EdgeS002G021082F02AtanH2 q11EdgeS002G021082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1c0de0c57b3ddce5 : q11EdgeS002G021082F02AtanH1 = N3.frac (2465116035801057092874003005870035916057229858106177805941437041672145472619908368759452872260725147) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G021082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F02AtanH1_exact : hsum (-q11EdgeS002G021082F02AtanDown ^ 2) 1 5 = q11EdgeS002G021082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G021082F02AtanDown = N3.frac (39915639059) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39915639059 : Int) * (39915639059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1593258241488366405481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F02AtanDown ^ 2) = (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) := pow_two q11EdgeS002G021082F02AtanDown
  have hBridge8 : (q11EdgeS002G021082F02AtanDown ^ 2) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F02AtanDown ^ 2)) = N3.frac (-1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F02AtanH1 = N3.frac (2465116035801057092874003005870035916057229858106177805941437041672145472619908368759452872260725147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c0de0c57b3ddce5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F02AtanH2 = N3.frac (1223273564098041642471298855181389732588629076989456324935510418723837678493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1488ae72b8a6047d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1593258241488366405481 : Int) * (1223273564098041642471298855181389732588629076989456324935510418723837678493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1948990687594052292247064755796776308893865215756143347396015362518310656731466517068338151020133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F02AtanDown ^ 2)) * q11EdgeS002G021082F02AtanH2) = N3.frac (-1948990687594052292247064755796776308893865215756143347396015362518310656731466517068338151020133) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1948990687594052292247064755796776308893865215756143347396015362518310656731466517068338151020133 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465116035801057092874003005870035916057229858106177805941437041672145472619908368759452872260725147 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082F02AtanDown ^ 2)) * q11EdgeS002G021082F02AtanH2)) = N3.frac (2465116035801057092874003005870035916057229858106177805941437041672145472619908368759452872260725147) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465116035801057092874003005870035916057229858106177805941437041672145472619908368759452872260725147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465116035801057092874003005870035916057229858106177805941437041672145472619908368759452872260725147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082F02AtanDown ^ 2)) * q11EdgeS002G021082F02AtanH2)) = q11EdgeS002G021082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F02AtanDown ^ 2) 1 4 q11EdgeS002G021082F02AtanH2 q11EdgeS002G021082F02AtanH1 q11EdgeS002G021082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_291f55b0b76522b0 : q11EdgeS002G021082F02AtanH0 = N3.frac (8943568261130873098050529188965808002026598067670831305120221675358189725320719138432385571326486421049944613064279169217133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G021082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F02AtanH0_exact : hsum (-q11EdgeS002G021082F02AtanDown ^ 2) 0 6 = q11EdgeS002G021082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G021082F02AtanDown = N3.frac (39915639059) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39915639059 : Int) * (39915639059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1593258241488366405481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F02AtanDown ^ 2) = (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) := pow_two q11EdgeS002G021082F02AtanDown
  have hBridge8 : (q11EdgeS002G021082F02AtanDown ^ 2) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F02AtanDown ^ 2)) = N3.frac (-1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F02AtanH0 = N3.frac (8943568261130873098050529188965808002026598067670831305120221675358189725320719138432385571326486421049944613064279169217133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_291f55b0b76522b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F02AtanH1 = N3.frac (2465116035801057092874003005870035916057229858106177805941437041672145472619908368759452872260725147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c0de0c57b3ddce5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1593258241488366405481 : Int) * (2465116035801057092874003005870035916057229858106177805941437041672145472619908368759452872260725147 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3927566440265165107230742024628142525832504482428166838012995055154284967635600959335577789191164875459877821290895330707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F02AtanDown ^ 2)) * q11EdgeS002G021082F02AtanH1) = N3.frac (-3927566440265165107230742024628142525832504482428166838012995055154284967635600959335577789191164875459877821290895330707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3927566440265165107230742024628142525832504482428166838012995055154284967635600959335577789191164875459877821290895330707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943568261130873098050529188965808002026598067670831305120221675358189725320719138432385571326486421049944613064279169217133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082F02AtanDown ^ 2)) * q11EdgeS002G021082F02AtanH1)) = N3.frac (8943568261130873098050529188965808002026598067670831305120221675358189725320719138432385571326486421049944613064279169217133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943568261130873098050529188965808002026598067670831305120221675358189725320719138432385571326486421049944613064279169217133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943568261130873098050529188965808002026598067670831305120221675358189725320719138432385571326486421049944613064279169217133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082F02AtanDown ^ 2)) * q11EdgeS002G021082F02AtanH1)) = q11EdgeS002G021082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F02AtanDown ^ 2) 0 5 q11EdgeS002G021082F02AtanH1 q11EdgeS002G021082F02AtanH0 q11EdgeS002G021082F02AtanH1_exact hBridge33
theorem q11EdgeS002G021082F02AtanP0_exact : (q11EdgeS002G021082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G021082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G021082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3aa75544ca0d4eb1 : q11EdgeS002G021082F02AtanP1 = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G021082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F02AtanP1_exact : (q11EdgeS002G021082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G021082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G021082F02AtanP1 = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3aa75544ca0d4eb1
  have hBridge2 : q11EdgeS002G021082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082F02AtanDown = N3.frac (39915639059) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39915639059 : Int) * (39915639059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1593258241488366405481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F02AtanDown ^ 2) = (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) := pow_two q11EdgeS002G021082F02AtanDown
  have hBridge10 : (q11EdgeS002G021082F02AtanDown ^ 2) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1593258241488366405481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1593258241488366405481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F02AtanP0 * (q11EdgeS002G021082F02AtanDown ^ 2)) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1593258241488366405481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1593258241488366405481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F02AtanP0 * (q11EdgeS002G021082F02AtanDown ^ 2)) = q11EdgeS002G021082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F02AtanDown ^ 2) 0 q11EdgeS002G021082F02AtanP0 q11EdgeS002G021082F02AtanP1 q11EdgeS002G021082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e4d869c6034fd4a5 : q11EdgeS002G021082F02AtanP2 = N3.frac (2538471824070601681558803383844432506841361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G021082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F02AtanP2_exact : (q11EdgeS002G021082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G021082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G021082F02AtanP2 = N3.frac (2538471824070601681558803383844432506841361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e4d869c6034fd4a5
  have hBridge2 : q11EdgeS002G021082F02AtanP1 = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3aa75544ca0d4eb1
  have hBridge3 : q11EdgeS002G021082F02AtanDown = N3.frac (39915639059) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39915639059 : Int) * (39915639059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1593258241488366405481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F02AtanDown ^ 2) = (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) := pow_two q11EdgeS002G021082F02AtanDown
  have hBridge10 : (q11EdgeS002G021082F02AtanDown ^ 2) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1593258241488366405481 : Int) * (1593258241488366405481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2538471824070601681558803383844432506841361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F02AtanP1 * (q11EdgeS002G021082F02AtanDown ^ 2)) = N3.frac (2538471824070601681558803383844432506841361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2538471824070601681558803383844432506841361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2538471824070601681558803383844432506841361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F02AtanP1 * (q11EdgeS002G021082F02AtanDown ^ 2)) = q11EdgeS002G021082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F02AtanDown ^ 2) 1 q11EdgeS002G021082F02AtanP1 q11EdgeS002G021082F02AtanP2 q11EdgeS002G021082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_148e9b67b1ee02c4 : q11EdgeS002G021082F02AtanP3 = N3.frac (4044441154486492655108178374196615366993012303166426412667899641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G021082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F02AtanP3_exact : (q11EdgeS002G021082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G021082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G021082F02AtanP3 = N3.frac (4044441154486492655108178374196615366993012303166426412667899641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_148e9b67b1ee02c4
  have hBridge2 : q11EdgeS002G021082F02AtanP2 = N3.frac (2538471824070601681558803383844432506841361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e4d869c6034fd4a5
  have hBridge3 : q11EdgeS002G021082F02AtanDown = N3.frac (39915639059) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39915639059 : Int) * (39915639059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1593258241488366405481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F02AtanDown ^ 2) = (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) := pow_two q11EdgeS002G021082F02AtanDown
  have hBridge10 : (q11EdgeS002G021082F02AtanDown ^ 2) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2538471824070601681558803383844432506841361 : Int) * (1593258241488366405481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4044441154486492655108178374196615366993012303166426412667899641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F02AtanP2 * (q11EdgeS002G021082F02AtanDown ^ 2)) = N3.frac (4044441154486492655108178374196615366993012303166426412667899641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4044441154486492655108178374196615366993012303166426412667899641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4044441154486492655108178374196615366993012303166426412667899641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F02AtanP2 * (q11EdgeS002G021082F02AtanDown ^ 2)) = q11EdgeS002G021082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F02AtanDown ^ 2) 2 q11EdgeS002G021082F02AtanP2 q11EdgeS002G021082F02AtanP3 q11EdgeS002G021082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6c9edb96edcfa299 : q11EdgeS002G021082F02AtanP4 = N3.frac (6443839201600327734733070175528828113581035849369004346644994600858911192069220332321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G021082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F02AtanP4_exact : (q11EdgeS002G021082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G021082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G021082F02AtanP4 = N3.frac (6443839201600327734733070175528828113581035849369004346644994600858911192069220332321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6c9edb96edcfa299
  have hBridge2 : q11EdgeS002G021082F02AtanP3 = N3.frac (4044441154486492655108178374196615366993012303166426412667899641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_148e9b67b1ee02c4
  have hBridge3 : q11EdgeS002G021082F02AtanDown = N3.frac (39915639059) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39915639059 : Int) * (39915639059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1593258241488366405481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F02AtanDown ^ 2) = (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) := pow_two q11EdgeS002G021082F02AtanDown
  have hBridge10 : (q11EdgeS002G021082F02AtanDown ^ 2) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4044441154486492655108178374196615366993012303166426412667899641 : Int) * (1593258241488366405481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6443839201600327734733070175528828113581035849369004346644994600858911192069220332321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F02AtanP3 * (q11EdgeS002G021082F02AtanDown ^ 2)) = N3.frac (6443839201600327734733070175528828113581035849369004346644994600858911192069220332321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6443839201600327734733070175528828113581035849369004346644994600858911192069220332321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6443839201600327734733070175528828113581035849369004346644994600858911192069220332321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F02AtanP3 * (q11EdgeS002G021082F02AtanDown ^ 2)) = q11EdgeS002G021082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F02AtanDown ^ 2) 3 q11EdgeS002G021082F02AtanP3 q11EdgeS002G021082F02AtanP4 q11EdgeS002G021082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d09ecd62318f6477 : q11EdgeS002G021082F02AtanP5 = N3.frac (10266699914775537140047434950995762681677808902445469301821898763965846850253537911013437835594807055851401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G021082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F02AtanP5_exact : (q11EdgeS002G021082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G021082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G021082F02AtanP5 = N3.frac (10266699914775537140047434950995762681677808902445469301821898763965846850253537911013437835594807055851401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d09ecd62318f6477
  have hBridge2 : q11EdgeS002G021082F02AtanP4 = N3.frac (6443839201600327734733070175528828113581035849369004346644994600858911192069220332321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6c9edb96edcfa299
  have hBridge3 : q11EdgeS002G021082F02AtanDown = N3.frac (39915639059) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39915639059 : Int) * (39915639059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1593258241488366405481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F02AtanDown ^ 2) = (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) := pow_two q11EdgeS002G021082F02AtanDown
  have hBridge10 : (q11EdgeS002G021082F02AtanDown ^ 2) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6443839201600327734733070175528828113581035849369004346644994600858911192069220332321 : Int) * (1593258241488366405481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (10266699914775537140047434950995762681677808902445469301821898763965846850253537911013437835594807055851401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F02AtanP4 * (q11EdgeS002G021082F02AtanDown ^ 2)) = N3.frac (10266699914775537140047434950995762681677808902445469301821898763965846850253537911013437835594807055851401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10266699914775537140047434950995762681677808902445469301821898763965846850253537911013437835594807055851401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (10266699914775537140047434950995762681677808902445469301821898763965846850253537911013437835594807055851401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F02AtanP4 * (q11EdgeS002G021082F02AtanDown ^ 2)) = q11EdgeS002G021082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F02AtanDown ^ 2) 4 q11EdgeS002G021082F02AtanP4 q11EdgeS002G021082F02AtanP5 q11EdgeS002G021082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_98d600b7a7f68464 : q11EdgeS002G021082F02AtanP6 = N3.frac (16357504252104033547113164980621410749515396743157521770091572153501190720518619690634550476407423756198072472101526114447928881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G021082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F02AtanP6_exact : (q11EdgeS002G021082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G021082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G021082F02AtanP6 = N3.frac (16357504252104033547113164980621410749515396743157521770091572153501190720518619690634550476407423756198072472101526114447928881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_98d600b7a7f68464
  have hBridge2 : q11EdgeS002G021082F02AtanP5 = N3.frac (10266699914775537140047434950995762681677808902445469301821898763965846850253537911013437835594807055851401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d09ecd62318f6477
  have hBridge3 : q11EdgeS002G021082F02AtanDown = N3.frac (39915639059) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39915639059 : Int) * (39915639059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1593258241488366405481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F02AtanDown ^ 2) = (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanDown) := pow_two q11EdgeS002G021082F02AtanDown
  have hBridge10 : (q11EdgeS002G021082F02AtanDown ^ 2) = N3.frac (1593258241488366405481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10266699914775537140047434950995762681677808902445469301821898763965846850253537911013437835594807055851401 : Int) * (1593258241488366405481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (16357504252104033547113164980621410749515396743157521770091572153501190720518619690634550476407423756198072472101526114447928881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F02AtanP5 * (q11EdgeS002G021082F02AtanDown ^ 2)) = N3.frac (16357504252104033547113164980621410749515396743157521770091572153501190720518619690634550476407423756198072472101526114447928881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16357504252104033547113164980621410749515396743157521770091572153501190720518619690634550476407423756198072472101526114447928881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (16357504252104033547113164980621410749515396743157521770091572153501190720518619690634550476407423756198072472101526114447928881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F02AtanP5 * (q11EdgeS002G021082F02AtanDown ^ 2)) = q11EdgeS002G021082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F02AtanDown ^ 2) 5 q11EdgeS002G021082F02AtanP5 q11EdgeS002G021082F02AtanP6 q11EdgeS002G021082F02AtanP5_exact hBridge19
def q11EdgeS002G021082F02AtanSeries : QI := ⟨((5610439949284060232100216492853454764245974227960362928008525072837108563567513258402353948513469218053178218095453311267544070772476072453886946816309318517701 : Rat) / (45045 * 2 ^ 520)), ((5610439949424679400073937595853022258047261598222477051109790600779563473818294258294561773325492092667267803208944601625525257212745086178808629678128656940091 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G021082F02AtanShifted : QI := ⟨((5610439949284060232100216492853454764245974227960362928008525072837108563567513258402353948513469218053178218095453311267544070772476072453886946816309318517701 : Rat) / (45045 * 2 ^ 520)), ((5610439949424679400073937595853022258047261598222477051109790600779563473818294258294561773325492092667267803208944601625525257212745086178808629678128656940091 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G021082F02AtanPositive : QI := ⟨((4525263946021981446997822149724442639650060802932593558741142307452222796952161463595631678177415441552308437190366811020230862447477251635688473098456435771215389860735843057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4525263946024663544790386220035054856224342241264172147546932632820719556188806494879768255908593561531856726158404975949246250312674283645778863928218654799187296384648905999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G021082F02AtanValue : QI := ⟨((843605354185 : Rat) / 549755813888), ((421802677093 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_f44c706ac02e8de2 : q11EdgeS002G021082F02AtanSeries.lo = N3.frac (5610439949284060232100216492853454764245974227960362928008525072837108563567513258402353948513469218053178218095453311267544070772476072453886946816309318517701) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e1456c1774e8560 : q11EdgeS002G021082F02AtanSeries.hi = N3.frac (5610439949424679400073937595853022258047261598222477051109790600779563473818294258294561773325492092667267803208944601625525257212745086178808629678128656940091) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F02AtanSeries_exact : atser q11EdgeS002G021082F02AtanRatio = q11EdgeS002G021082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G021082F02AtanRatio q11EdgeS002G021082F02AtanDown q11EdgeS002G021082F02AtanUp q11EdgeS002G021082F02AtanH0 q11EdgeS002G021082F02AtanP6 q11EdgeS002G021082F02AtanSeries
    q11EdgeS002G021082F02AtanDown_exact q11EdgeS002G021082F02AtanUp_exact q11EdgeS002G021082F02AtanH0_exact q11EdgeS002G021082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F02AtanDown = N3.frac (39915639059) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G021082F02AtanUp = N3.frac (9978909765) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G021082F02AtanH0 = N3.frac (8943568261130873098050529188965808002026598067670831305120221675358189725320719138432385571326486421049944613064279169217133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_291f55b0b76522b0
  have hBridge7 : q11EdgeS002G021082F02AtanP6 = N3.frac (16357504252104033547113164980621410749515396743157521770091572153501190720518619690634550476407423756198072472101526114447928881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_98d600b7a7f68464
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (39915639059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39915639059 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G021082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (39915639059 : Int) * (8943568261130873098050529188965808002026598067670831305120221675358189725320719138432385571326486421049944613064279169217133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (356988242610828189743318039650703197701187628986815759197656666995665775615544178143980557541387531829294288987015183284483464426797847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanH0) = N3.frac (356988242610828189743318039650703197701187628986815759197656666995665775615544178143980557541387531829294288987015183284483464426797847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (39915639059 : Int) * (16357504252104033547113164980621410749515396743157521770091572153501190720518619690634550476407423756198072472101526114447928881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (652920235633042344384596564793602961005039235563059766955909975457008871926941368860258959490995221680464274907928363587366254264097762979 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanP6) = N3.frac (652920235633042344384596564793602961005039235563059766955909975457008871926941368860258959490995221680464274907928363587366254264097762979) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (652920235633042344384596564793602961005039235563059766955909975457008871926941368860258959490995221680464274907928363587366254264097762979 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (652920235633042344384596564793602961005039235563059766955909975457008871926941368860258959490995221680464274907928363587366254264097762979 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanP6) / (13 : Rat)) = N3.frac (652920235633042344384596564793602961005039235563059766955909975457008871926941368860258959490995221680464274907928363587366254264097762979) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((356988242610828189743318039650703197701187628986815759197656666995665775615544178143980557541387531829294288987015183284483464426797847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (652920235633042344384596564793602961005039235563059766955909975457008871926941368860258959490995221680464274907928363587366254264097762979 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5610439949284060232100216492853454764245974227960362928008525072837108563567513258402353948513469218053178218095453311267544070772476072453886946816309318517701 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanH0) - ((q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanP6) / (13 : Rat))) = N3.frac (5610439949284060232100216492853454764245974227960362928008525072837108563567513258402353948513469218053178218095453311267544070772476072453886946816309318517701) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((356988242610828189743318039650703197701187628986815759197656666995665775615544178143980557541387531829294288987015183284483464426797847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (652920235633042344384596564793602961005039235563059766955909975457008871926941368860258959490995221680464274907928363587366254264097762979 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5610439949284060236624953725790438210831228421980031447773446975289112748571969388319425430967172904254772807368050197513161495884419632114335088866506815962171 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanH0) + ((q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanP6) / (13 : Rat))) = N3.frac (5610439949284060236624953725790438210831228421980031447773446975289112748571969388319425430967172904254772807368050197513161495884419632114335088866506815962171) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9978909765 : Int) * 1099511627776 - (39915639059 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G021082F02AtanUp - q11EdgeS002G021082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5610439949284060236624953725790438210831228421980031447773446975289112748571969388319425430967172904254772807368050197513161495884419632114335088866506815962171 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5610439949424679400073937595853022258047261598222477051109790600779563473818294258294561773325492092667267803208944601625525257212745086178808629678128656940091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanH0) + ((q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G021082F02AtanUp - q11EdgeS002G021082F02AtanDown)) = N3.frac (5610439949424679400073937595853022258047261598222477051109790600779563473818294258294561773325492092667267803208944601625525257212745086178808629678128656940091) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G021082F02AtanSeries.lo = N3.frac (5610439949284060232100216492853454764245974227960362928008525072837108563567513258402353948513469218053178218095453311267544070772476072453886946816309318517701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f44c706ac02e8de2
  have hBridge52 : q11EdgeS002G021082F02AtanSeries.hi = N3.frac (5610439949424679400073937595853022258047261598222477051109790600779563473818294258294561773325492092667267803208944601625525257212745086178808629678128656940091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e1456c1774e8560
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5610439949284060232100216492853454764245974227960362928008525072837108563567513258402353948513469218053178218095453311267544070772476072453886946816309318517701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5610439949284060232100216492853454764245974227960362928008525072837108563567513258402353948513469218053178218095453311267544070772476072453886946816309318517701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanH0) - ((q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanP6) / (13 : Rat))) = q11EdgeS002G021082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5610439949424679400073937595853022258047261598222477051109790600779563473818294258294561773325492092667267803208944601625525257212745086178808629678128656940091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5610439949424679400073937595853022258047261598222477051109790600779563473818294258294561773325492092667267803208944601625525257212745086178808629678128656940091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanH0) + ((q11EdgeS002G021082F02AtanDown * q11EdgeS002G021082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G021082F02AtanUp - q11EdgeS002G021082F02AtanDown)) = q11EdgeS002G021082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b71fa9a713bfa7fa : q11EdgeS002G021082F02AtanShifted.lo = N3.frac (5610439949284060232100216492853454764245974227960362928008525072837108563567513258402353948513469218053178218095453311267544070772476072453886946816309318517701) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f44c4ea33b5f32de : q11EdgeS002G021082F02AtanShifted.hi = N3.frac (5610439949424679400073937595853022258047261598222477051109790600779563473818294258294561773325492092667267803208944601625525257212745086178808629678128656940091) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F02AtanShifted_exact : atanS q11EdgeS002G021082F02AtanReduced = q11EdgeS002G021082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G021082F02AtanReduced q11EdgeS002G021082F02AtanRatio q11EdgeS002G021082F02AtanIndex q11EdgeS002G021082F02AtanSeries q11EdgeS002G021082F02AtanShifted
    q11EdgeS002G021082F02AtanIndex_exact q11EdgeS002G021082F02AtanRatio_exact q11EdgeS002G021082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F02AtanSeries.lo = N3.frac (5610439949284060232100216492853454764245974227960362928008525072837108563567513258402353948513469218053178218095453311267544070772476072453886946816309318517701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f44c706ac02e8de2
  have hBridge5 : q11EdgeS002G021082F02AtanSeries.hi = N3.frac (5610439949424679400073937595853022258047261598222477051109790600779563473818294258294561773325492092667267803208944601625525257212745086178808629678128656940091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e1456c1774e8560
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5610439949284060232100216492853454764245974227960362928008525072837108563567513258402353948513469218053178218095453311267544070772476072453886946816309318517701 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5610439949284060232100216492853454764245974227960362928008525072837108563567513258402353948513469218053178218095453311267544070772476072453886946816309318517701 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G021082F02AtanSeries.lo) = N3.frac (5610439949284060232100216492853454764245974227960362928008525072837108563567513258402353948513469218053178218095453311267544070772476072453886946816309318517701) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5610439949424679400073937595853022258047261598222477051109790600779563473818294258294561773325492092667267803208944601625525257212745086178808629678128656940091 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5610439949424679400073937595853022258047261598222477051109790600779563473818294258294561773325492092667267803208944601625525257212745086178808629678128656940091 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G021082F02AtanSeries.hi) = N3.frac (5610439949424679400073937595853022258047261598222477051109790600779563473818294258294561773325492092667267803208944601625525257212745086178808629678128656940091) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G021082F02AtanShifted.lo = N3.frac (5610439949284060232100216492853454764245974227960362928008525072837108563567513258402353948513469218053178218095453311267544070772476072453886946816309318517701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b71fa9a713bfa7fa
  have hBridge17 : q11EdgeS002G021082F02AtanShifted.hi = N3.frac (5610439949424679400073937595853022258047261598222477051109790600779563473818294258294561773325492092667267803208944601625525257212745086178808629678128656940091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f44c4ea33b5f32de
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5610439949284060232100216492853454764245974227960362928008525072837108563567513258402353948513469218053178218095453311267544070772476072453886946816309318517701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5610439949284060232100216492853454764245974227960362928008525072837108563567513258402353948513469218053178218095453311267544070772476072453886946816309318517701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G021082F02AtanSeries.lo) = q11EdgeS002G021082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5610439949424679400073937595853022258047261598222477051109790600779563473818294258294561773325492092667267803208944601625525257212745086178808629678128656940091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5610439949424679400073937595853022258047261598222477051109790600779563473818294258294561773325492092667267803208944601625525257212745086178808629678128656940091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G021082F02AtanSeries.hi) = q11EdgeS002G021082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G021082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5f30d398323338eb : q11EdgeS002G021082F02AtanPositive.lo = N3.frac (4525263946021981446997822149724442639650060802932593558741142307452222796952161463595631678177415441552308437190366811020230862447477251635688473098456435771215389860735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_25d15297f833706c : q11EdgeS002G021082F02AtanPositive.hi = N3.frac (4525263946024663544790386220035054856224342241264172147546932632820719556188806494879768255908593561531856726158404975949246250312674283645778863928218654799187296384648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F02AtanPositive_exact : atanP q11EdgeS002G021082F02AtanMagnitude = q11EdgeS002G021082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G021082F02AtanMagnitude q11EdgeS002G021082F02AtanReduced q11EdgeS002G021082F02AtanShifted q11EdgeS002G021082F02AtanPositive
    q11EdgeS002G021082F02AtanReduced_exact q11EdgeS002G021082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F02AtanMagnitude = N3.frac (24603494070926571106421) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (1 : Int) * 893182176650000000000 < (24603494070926571106421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23710311894276571106420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G021082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G021082F02AtanShifted.lo = N3.frac (5610439949284060232100216492853454764245974227960362928008525072837108563567513258402353948513469218053178218095453311267544070772476072453886946816309318517701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b71fa9a713bfa7fa
  have hBridge24 : q11EdgeS002G021082F02AtanShifted.hi = N3.frac (5610439949424679400073937595853022258047261598222477051109790600779563473818294258294561773325492092667267803208944601625525257212745086178808629678128656940091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f44c4ea33b5f32de
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5610439949424679400073937595853022258047261598222477051109790600779563473818294258294561773325492092667267803208944601625525257212745086178808629678128656940091 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4525263946021981446997822149724442639650060802932593558741142307452222796952161463595631678177415441552308437190366811020230862447477251635688473098456435771215389860735843057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082F02AtanShifted.hi) = N3.frac (4525263946021981446997822149724442639650060802932593558741142307452222796952161463595631678177415441552308437190366811020230862447477251635688473098456435771215389860735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5610439949284060232100216492853454764245974227960362928008525072837108563567513258402353948513469218053178218095453311267544070772476072453886946816309318517701 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4525263946024663544790386220035054856224342241264172147546932632820719556188806494879768255908593561531856726158404975949246250312674283645778863928218654799187296384648905999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082F02AtanShifted.lo) = N3.frac (4525263946024663544790386220035054856224342241264172147546932632820719556188806494879768255908593561531856726158404975949246250312674283645778863928218654799187296384648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G021082F02AtanPositive.lo = N3.frac (4525263946021981446997822149724442639650060802932593558741142307452222796952161463595631678177415441552308437190366811020230862447477251635688473098456435771215389860735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f30d398323338eb
  have hBridge46 : q11EdgeS002G021082F02AtanPositive.hi = N3.frac (4525263946024663544790386220035054856224342241264172147546932632820719556188806494879768255908593561531856726158404975949246250312674283645778863928218654799187296384648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25d15297f833706c
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4525263946021981446997822149724442639650060802932593558741142307452222796952161463595631678177415441552308437190366811020230862447477251635688473098456435771215389860735843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4525263946021981446997822149724442639650060802932593558741142307452222796952161463595631678177415441552308437190366811020230862447477251635688473098456435771215389860735843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082F02AtanShifted.hi) = q11EdgeS002G021082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4525263946024663544790386220035054856224342241264172147546932632820719556188806494879768255908593561531856726158404975949246250312674283645778863928218654799187296384648905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4525263946024663544790386220035054856224342241264172147546932632820719556188806494879768255908593561531856726158404975949246250312674283645778863928218654799187296384648905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082F02AtanShifted.lo) = q11EdgeS002G021082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G021082F02AtanValue_exact : atanI q11EdgeS002G021082F02AtanArgument = q11EdgeS002G021082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G021082F02AtanArgument q11EdgeS002G021082F02AtanMagnitude q11EdgeS002G021082F02AtanPositive q11EdgeS002G021082F02AtanValue
    q11EdgeS002G021082F02AtanMagnitude_exact q11EdgeS002G021082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F02AtanArgument = N3.frac (24603494070926571106421) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (0 : Int) * 893182176650000000000 ≤ (24603494070926571106421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24603494070926571106421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G021082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082F02AtanPositive.lo = N3.frac (4525263946021981446997822149724442639650060802932593558741142307452222796952161463595631678177415441552308437190366811020230862447477251635688473098456435771215389860735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f30d398323338eb
  have hBridge10 : q11EdgeS002G021082F02AtanPositive.hi = N3.frac (4525263946024663544790386220035054856224342241264172147546932632820719556188806494879768255908593561531856726158404975949246250312674283645778863928218654799187296384648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25d15297f833706c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1687210708370 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4525263946021981446997822149724442639650060802932593558741142307452222796952161463595631678177415441552308437190366811020230862447477251635688473098456435771215389860735843057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 846685764068602280893408739273611589462208136877073928428128136279893524655109776477278914730099264213496852347687389133471988498411520565309353681169823680112748749737951232 rfl
  have hInt13 : (4525263946021981446997822149724442639650060802932593558741142307452222796952161463595631678177415441552308437190366811020230862447477251635688473098456435771215389860735843057 : Int) * 1099511627776 < ((1687210708370 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2102311834585031929801473858598372486769764682403123140417369057237913412525861530017059111446307790963736961382831478838731837923776630036434316824099014719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G021082F02AtanPositive.lo) = N3.frac (1687210708370) 1099511627776 := root129_rdn_cert (1687210708370 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1687210708372 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4525263946024663544790386220035054856224342241264172147546932632820719556188806494879768255908593561531856726158404975949246250312674283645778863928218654799187296384648905999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 846685875171505406191878314101258190726771119120369439651169721226428123797590617892548533462259241479528997010833125776054486454686248091446433647132403385878453218101428223 rfl
  have hInt17 : (4525263946024663544790386220035054856224342241264172147546932632820719556188806494879768255908593561531856726158404975949246250312674283645778863928218654799187296384648905999 : Int) * 1099511627776 ≤ (1687210708372 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2102311723482128804503004283770725885505201700159827629194327472291378813383380688601789492714147813697704816719685742196149339967501902510297236858136435014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G021082F02AtanPositive.hi) = N3.frac (1687210708372) 1099511627776 := root129_rup_cert (1687210708372 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G021082F02AtanValue.lo = N3.frac (843605354185) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G021082F02AtanValue.hi = N3.frac (421802677093) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1687210708370 : Int) * 549755813888 = (843605354185 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G021082F02AtanPositive.lo) = q11EdgeS002G021082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1687210708372 : Int) * 274877906944 = (421802677093 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G021082F02AtanPositive.hi) = q11EdgeS002G021082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G021082F02 : EV := ⟨⟨((432731979937 : Rat) / 137438953472), ((3461855839627 : Rat) / 1099511627776)⟩, ⟨((3492142164099 : Rat) / 2199023255552), ((436517770519 : Rat) / 274877906944)⟩, ⟨((843605354185 : Rat) / 549755813888), ((421802677093 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G021082F02AtU_exact : edge q11EdgeS002G021082F02U q11EdgeS002G021082Y = q11EdgeS002G021082F02 := by
  refine q11Edge082_exact q11EdgeS002G021082F02U q11EdgeS002G021082Y q11EdgeS002G021082F02LogArgument q11EdgeS002G021082F02AtanArgument q11EdgeS002G021082F02LogValue q11EdgeS002G021082F02AtanValue q11EdgeS002G021082F02
    q11EdgeS002G021082F02LogArgument_exact q11EdgeS002G021082F02AtanArgument_exact q11EdgeS002G021082F02LogValue_exact q11EdgeS002G021082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F02U = N3.frac (24603494070926571106421) (5030425598317546645000) := rfl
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
  have hInt18 : (0 : Int) * 5030425598317546645000 ≤ (24603494070926571106421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24603494070926571106421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G021082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006085119663509329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006085119663509328 rfl
  have hInt22 : (0 : Int) * 1006085119663509329 ≤ (178636435330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178636435330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G021082F02LogValue.lo = N3.frac (3492142164099) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G021082F02LogValue.hi = N3.frac (436517770519) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3492142164099 : Int) * (2199023255552 : Int) = (3492142164099 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F02LogValue.lo) = N3.frac (3492142164099) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (436517770519 : Int) * (274877906944 : Int) = (436517770519 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F02LogValue.hi) = N3.frac (436517770519) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G021082F02AtanValue.lo = N3.frac (843605354185) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G021082F02AtanValue.hi = N3.frac (421802677093) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3492142164099 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1293118908547 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F02LogValue.lo) - (1 : Rat)) = N3.frac (1293118908547) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24603494070926571106421 : Int) * (1293118908547 : Int) * (11062022876024368877173515223040000 : Int) = (31815243399439153434116309703480287 : Int) * 5030425598317546645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F02LogValue.lo) - (1 : Rat))) = N3.frac (31815243399439153434116309703480287) (11062022876024368877173515223040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4321102685947019092645904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (178636435330000000 : Int) * (843605354185 : Int) * (4321102685947019092645904384 : Int) = (1177333228882113260594140625 : Int) * 1006085119663509329 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G021082Y * q11EdgeS002G021082F02AtanValue.lo) = N3.frac (1177333228882113260594140625) (4321102685947019092645904384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4321102685947019092645904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31815243399439153434116309703480287 : Int) * 4321102685947019092645904384 + (1177333228882113260594140625 : Int) * 11062022876024368877173515223040000) * (11062022876024368877173515223040000 : Int) = (34829216465377363381237309703480287 : Int) * 11062022876024368877173515223040000 * 4321102685947019092645904384 := rfl
  have hBridge57 : ((q11EdgeS002G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F02AtanValue.lo)) = N3.frac (34829216465377363381237309703480287) (11062022876024368877173515223040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((436517770519 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (161639863575 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F02LogValue.hi) - (1 : Rat)) = N3.frac (161639863575) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55310114380121844385867576115200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24603494070926571106421 : Int) * (161639863575 : Int) * (55310114380121844385867576115200 : Int) = (159076217003715693099377089860603 : Int) * 5030425598317546645000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F02LogValue.hi) - (1 : Rat))) = N3.frac (159076217003715693099377089860603) (55310114380121844385867576115200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2160551342973509546322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (178636435330000000 : Int) * (421802677093 : Int) * (2160551342973509546322952192 : Int) = (588666614441754428872578125 : Int) * 1006085119663509329 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G021082Y * q11EdgeS002G021082F02AtanValue.hi) = N3.frac (588666614441754428872578125) (2160551342973509546322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55310114380121844385867576115200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2160551342973509546322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55310114380121844385867576115200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((159076217003715693099377089860603 : Int) * 2160551342973509546322952192 + (588666614441754428872578125 : Int) * 55310114380121844385867576115200) * (55310114380121844385867576115200 : Int) = (174146082333424606478515089860603 : Int) * 55310114380121844385867576115200 * 2160551342973509546322952192 := rfl
  have hBridge77 : ((q11EdgeS002G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F02AtanValue.hi)) = N3.frac (174146082333424606478515089860603) (55310114380121844385867576115200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11062022876024368877173515223040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3461855839496 : Int) * 11062022876024368877173515223040000 ≤ (34829216465377363381237309703480287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6428107166195194902175370509811712 rfl
  have hInt80 : (34829216465377363381237309703480287 : Int) * 1099511627776 < ((3461855839496 : Int)+1) * 11062022876024368877173515223040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4633915709829173974998144713228287 rfl
  have hBridge81 : (rdn ((q11EdgeS002G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F02AtanValue.lo))) = N3.frac (3461855839496) 1099511627776 := root129_rdn_cert (3461855839496 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55310114380121844385867576115200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3461855839627 : Int)-1) * 55310114380121844385867576115200 < (174146082333424606478515089860603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30201321143049583275358161993727 rfl
  have hInt84 : (174146082333424606478515089860603 : Int) * 1099511627776 ≤ (3461855839627 : Int) * 55310114380121844385867576115200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25108793237072261110509414121472 rfl
  have hBridge85 : (rup ((q11EdgeS002G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F02AtanValue.hi))) = N3.frac (3461855839627) 1099511627776 := root129_rup_cert (3461855839627 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G021082F02.g.lo = N3.frac (432731979937) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3461855839496 : Int) * 137438953472 = (432731979937 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F02AtanValue.lo))) = q11EdgeS002G021082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G021082F02.g.hi = N3.frac (3461855839627) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3461855839627 : Int) * 1099511627776 = (3461855839627 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F02AtanValue.hi))) = q11EdgeS002G021082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G021082F02.l.lo = N3.frac (3492142164099) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3492142164099 : Int) * 2199023255552 = (3492142164099 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F02LogValue.lo) = q11EdgeS002G021082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G021082F02.l.hi = N3.frac (436517770519) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (436517770519 : Int) * 274877906944 = (436517770519 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F02LogValue.hi) = q11EdgeS002G021082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G021082F02.a.lo = N3.frac (843605354185) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (843605354185 : Int) * 549755813888 = (843605354185 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G021082F02AtanValue.lo = q11EdgeS002G021082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G021082F02.a.hi = N3.frac (421802677093) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (421802677093 : Int) * 274877906944 = (421802677093 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G021082F02AtanValue.hi = q11EdgeS002G021082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G021082F02_exact : edge (q11EdgeS002G021082X + frequencyEdge 2) q11EdgeS002G021082Y = q11EdgeS002G021082F02 := by
  rw [q11EdgeS002G021082F02U_exact]
  exact q11EdgeS002G021082F02AtU_exact

end Li2Lean.P0.Q11Data
end
