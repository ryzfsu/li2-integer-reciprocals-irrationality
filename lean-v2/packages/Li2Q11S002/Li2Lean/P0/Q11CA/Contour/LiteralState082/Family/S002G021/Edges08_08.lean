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
def q11EdgeS002G021082P08U : Rat := ((5739398077235771187671 : Rat) / 5030425598317546645000)
def q11EdgeS002G021082P08LogArgument : Rat := ((33738464689662899136539975070269793902404241 : Rat) / 25305181700208447147234873291750756025000000)
def q11EdgeS002G021082P08AtanArgument : Rat := ((5739398077235771187671 : Rat) / 893182176650000000000)
theorem q11EdgeS002G021082P08U_exact : q11EdgeS002G021082X - pinnedEdge 8 = q11EdgeS002G021082P08U := by
  have hBridge1 : q11EdgeS002G021082X = N3.frac (12027430075132704493921) (5030425598317546645000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027430075132704493921 : Int) * 32 - (40 : Int) * 5030425598317546645000) * (5030425598317546645000 : Int) = (5739398077235771187671 : Int) * 5030425598317546645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G021082X - pinnedEdge 8) = N3.frac (5739398077235771187671) (5030425598317546645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G021082P08U = N3.frac (5739398077235771187671) (5030425598317546645000) := rfl
  have hInt9 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5739398077235771187671 : Int) * 5030425598317546645000 = (5739398077235771187671 : Int) * 5030425598317546645000 := rfl
  have hBridge12 : (q11EdgeS002G021082X - pinnedEdge 8) = q11EdgeS002G021082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G021082P08LogArgument_exact : q11EdgeS002G021082P08U ^ 2 + q11EdgeS002G021082Y ^ 2 = q11EdgeS002G021082P08LogArgument := by
  have hBridge1 : q11EdgeS002G021082P08U = N3.frac (5739398077235771187671) (5030425598317546645000) := rfl
  have hInt2 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5739398077235771187671 : Int) * (5739398077235771187671 : Int) * (25305181700208447147234873291750756025000000 : Int) = (32940690288977667331317475070269793902404241 : Int) * 5030425598317546645000 * 5030425598317546645000 := rfl
  have hBridge6 : (q11EdgeS002G021082P08U * q11EdgeS002G021082P08U) = N3.frac (32940690288977667331317475070269793902404241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P08U ^ 2) = (q11EdgeS002G021082P08U * q11EdgeS002G021082P08U) := pow_two q11EdgeS002G021082P08U
  have hBridge8 : (q11EdgeS002G021082P08U ^ 2) = N3.frac (32940690288977667331317475070269793902404241) (25305181700208447147234873291750756025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((32940690288977667331317475070269793902404241 : Int) * 1012207268008337885889394931670030241 + (31910976027409272208900000000000000 : Int) * 25305181700208447147234873291750756025000000) * (25305181700208447147234873291750756025000000 : Int) = (33738464689662899136539975070269793902404241 : Int) * 25305181700208447147234873291750756025000000 * 1012207268008337885889394931670030241 := rfl
  have hBridge21 : ((q11EdgeS002G021082P08U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = N3.frac (33738464689662899136539975070269793902404241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G021082P08LogArgument = N3.frac (33738464689662899136539975070269793902404241) (25305181700208447147234873291750756025000000) := rfl
  have hInt23 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33738464689662899136539975070269793902404241 : Int) * 25305181700208447147234873291750756025000000 = (33738464689662899136539975070269793902404241 : Int) * 25305181700208447147234873291750756025000000 := rfl
  have hBridge26 : ((q11EdgeS002G021082P08U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = q11EdgeS002G021082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G021082P08AtanArgument_exact : q11EdgeS002G021082P08U / q11EdgeS002G021082Y = q11EdgeS002G021082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G021082P08U = N3.frac (5739398077235771187671) (5030425598317546645000) := rfl
  have hBridge2 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (178636435330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5739398077235771187671 : Int) * 1006085119663509329 * (893182176650000000000 : Int) = (5739398077235771187671 : Int) * 5030425598317546645000 * (178636435330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G021082P08U / q11EdgeS002G021082Y) = N3.frac (5739398077235771187671) (893182176650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G021082P08AtanArgument = N3.frac (5739398077235771187671) (893182176650000000000) := rfl
  have hInt10 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5739398077235771187671 : Int) * 893182176650000000000 = (5739398077235771187671 : Int) * 893182176650000000000 := rfl
  have hBridge13 : (q11EdgeS002G021082P08U / q11EdgeS002G021082Y) = q11EdgeS002G021082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G021082P08LogK : Int := 0
def q11EdgeS002G021082P08LogDown : Rat := ((183242283483 : Rat) / 137438953472)
def q11EdgeS002G021082P08LogUp : Rat := ((1465938267865 : Rat) / 1099511627776)
def q11EdgeS002G021082P08LogY : Rat := ((45803330011 : Rat) / 320681236955)
theorem q11EdgeS002G021082P08LogK_exact : logRed q11EdgeS002G021082P08LogArgument = q11EdgeS002G021082P08LogK := by
  have hBridge1 : q11EdgeS002G021082P08LogArgument = N3.frac (33738464689662899136539975070269793902404241) (25305181700208447147234873291750756025000000) := rfl
  have hInt2 : (25305181700208447147234873291750756025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2279091020300342550169626823652677977090639 : Int) * 33738464689662899136539975070269793902404241 + (3038627930986067705225488349941504079096659 : Int) * 25305181700208447147234873291750756025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G021082P08LogArgument.num = (33738464689662899136539975070269793902404241 : Int) ∧ q11EdgeS002G021082P08LogArgument.den = (25305181700208447147234873291750756025000000 : Nat) := N3.canonical hInt2 (-2279091020300342550169626823652677977090639) (3038627930986067705225488349941504079096659) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33738464689662899136539975070269793902404241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33738464689662899136539975070269793902404241 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33738464689662899136539975070269793902404241 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25305181700208447147234873291750756025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25305181700208447147234873291750756025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25305181700208447147234873291750756025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33738464689662899136539975070269793902404241 : Int) * 1 * (25305181700208447147234873291750756025000000 : Int) = (33738464689662899136539975070269793902404241 : Int) * 25305181700208447147234873291750756025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G021082P08LogArgument / pow2z (0 : Int)) = N3.frac (33738464689662899136539975070269793902404241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25305181700208447147234873291750756025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25305181700208447147234873291750756024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (33738464689662899136539975070269793902404241 : Int) * 3 ≤ (4 : Int) * 25305181700208447147234873291750756025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5332731845091179319567956193642392787277 rfl
  have hBridge42 : (q11EdgeS002G021082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25305181700208447147234873291750756025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25305181700208447147234873291750756024999999 rfl
  have hInt45 : (2 : Int) * 25305181700208447147234873291750756025000000 ≤ (33738464689662899136539975070269793902404241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50605030668571803115150178627307869657212723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G021082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G021082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G021082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33738464689662899136539975070269793902404241 : Int) - (Nat.log2 25305181700208447147234873291750756025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G021082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS002G021082P08LogDown_exact : rdn (q11EdgeS002G021082P08LogArgument / pow2z q11EdgeS002G021082P08LogK) = q11EdgeS002G021082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G021082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G021082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P08LogArgument = N3.frac (33738464689662899136539975070269793902404241) (25305181700208447147234873291750756025000000) := rfl
  have hInt10 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33738464689662899136539975070269793902404241 : Int) * 1 * (25305181700208447147234873291750756025000000 : Int) = (33738464689662899136539975070269793902404241 : Int) * 25305181700208447147234873291750756025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P08LogArgument / pow2z q11EdgeS002G021082P08LogK) = N3.frac (33738464689662899136539975070269793902404241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25305181700208447147234873291750756025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1465938267864 : Int) * 25305181700208447147234873291750756025000000 ≤ (33738464689662899136539975070269793902404241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6991371573690539522181869815564421275798016 rfl
  have hInt18 : (33738464689662899136539975070269793902404241 : Int) * 1099511627776 < ((1465938267864 : Int)+1) * 25305181700208447147234873291750756025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18313810126517907625053003476186334749201983 rfl
  have hBridge19 : (rdn (q11EdgeS002G021082P08LogArgument / pow2z q11EdgeS002G021082P08LogK)) = N3.frac (1465938267864) 1099511627776 := root129_rdn_cert (1465938267864 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082P08LogDown = N3.frac (183242283483) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465938267864 : Int) * 137438953472 = (183242283483 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G021082P08LogArgument / pow2z q11EdgeS002G021082P08LogK)) = q11EdgeS002G021082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082P08LogUp_exact : rup (q11EdgeS002G021082P08LogArgument / pow2z q11EdgeS002G021082P08LogK) = q11EdgeS002G021082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G021082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G021082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P08LogArgument = N3.frac (33738464689662899136539975070269793902404241) (25305181700208447147234873291750756025000000) := rfl
  have hInt10 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33738464689662899136539975070269793902404241 : Int) * 1 * (25305181700208447147234873291750756025000000 : Int) = (33738464689662899136539975070269793902404241 : Int) * 25305181700208447147234873291750756025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P08LogArgument / pow2z q11EdgeS002G021082P08LogK) = N3.frac (33738464689662899136539975070269793902404241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25305181700208447147234873291750756025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1465938267865 : Int)-1) * 25305181700208447147234873291750756025000000 < (33738464689662899136539975070269793902404241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6991371573690539522181869815564421275798015 rfl
  have hInt18 : (33738464689662899136539975070269793902404241 : Int) * 1099511627776 ≤ (1465938267865 : Int) * 25305181700208447147234873291750756025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18313810126517907625053003476186334749201984 rfl
  have hBridge19 : (rup (q11EdgeS002G021082P08LogArgument / pow2z q11EdgeS002G021082P08LogK)) = N3.frac (1465938267865) 1099511627776 := root129_rup_cert (1465938267865 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082P08LogUp = N3.frac (1465938267865) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465938267865 : Int) * 1099511627776 = (1465938267865 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G021082P08LogArgument / pow2z q11EdgeS002G021082P08LogK)) = q11EdgeS002G021082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082P08LogY_exact : logCoordinate q11EdgeS002G021082P08LogDown = q11EdgeS002G021082P08LogY := by
  have hBridge1 : q11EdgeS002G021082P08LogDown = N3.frac (183242283483) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((183242283483 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (45803330011 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G021082P08LogDown - (1 : Rat)) = N3.frac (45803330011) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((183242283483 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (320681236955 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G021082P08LogDown + (1 : Rat)) = N3.frac (320681236955) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45803330011 : Int) * 137438953472 * (320681236955 : Int) = (45803330011 : Int) * 137438953472 * (320681236955 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G021082P08LogDown - (1 : Rat)) / (q11EdgeS002G021082P08LogDown + (1 : Rat))) = N3.frac (45803330011) (320681236955) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G021082P08LogDown = ((q11EdgeS002G021082P08LogDown - (1 : Rat)) / (q11EdgeS002G021082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G021082P08LogDown = N3.frac (45803330011) (320681236955) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G021082P08LogY = N3.frac (45803330011) (320681236955) := rfl
  have hInt23 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45803330011 : Int) * 320681236955 = (45803330011 : Int) * 320681236955 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G021082P08LogDown = q11EdgeS002G021082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G021082P08LogH0 : Rat := ((8025063774567901875923691951534286116255308162754993947012449742840655657403620134671103089828408094066161569852549788 : Rat) / 7970191123673026366766701081676734216994420874228188762902134276262180823552113850189000891657200813709789959892578125)
def q11EdgeS002G021082P08LogH1 : Rat := ((26155428214816148941835619888117054316260295991083108995850598639556906066249851174549495555303 : Rat) / 77503557145263082386992795533632939985883486920707370570714675560615085888999847496238770703125)
def q11EdgeS002G021082P08LogH2 : Rat := ((152963571619754771418423931987426437594758760532065444818293912402988768 : Rat) / 753658384969926928568307287257976525233740814838345768222228279965828125)
def q11EdgeS002G021082P08LogH3 : Rat := ((1063847995592223157359232969902204600634911101183 : Rat) / 7328708283297085641626550973631308332810047233125)
def q11EdgeS002G021082P08LogH4 : Rat := ((1150082518445746593733364 : Rat) / 10180809117763896909530475)
def q11EdgeS002G021082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082P08LogP1 : Rat := ((2097945040096573260121 : Rat) / 102836455734988857672025)
def q11EdgeS002G021082P08LogP2 : Rat := ((4401373391265812384144289894250398328934641 : Rat) / 10575336628134322715189828244778222702467600625)
def q11EdgeS002G021082P08LogP3 : Rat := ((9233839475819145390290448836793097376166993870258708806100751561 : Rat) / 1087530137041741599665667081180341306253594249405982349527024935015625)
def q11EdgeS002G021082P08LogP4 : Rat := ((19372087729342717990212551913852285729824020670185519341530500288769368672234049798881 : Rat) / 111837744798359426243856847811880144279774151400732136465677742511710080647907427844500390625)
def q11EdgeS002G021082P08LogP5 : Rat := ((40641575368090243335057838382234853247602757410829897658123885998239366352487400350435998781660602547724601 : Rat) / 11500997292457469504713854374713902189025138346649623034490814251460578388964089249911978198639539413722640634765625)
def q11EdgeS002G021082P08LogP6 : Rat := ((85263791465195989706927455539729961670603641108366828786681558504553534143295153302472446170848626344513938408108043209043936721 : Rat) / 1182721798974029264207746511127542223176833791542502856203872878692172517204688598765969463667760341139105893757436860534473754218994140625)
theorem q11EdgeS002G021082P08LogH6_exact : hsum (q11EdgeS002G021082P08LogY ^ 2) 6 0 = q11EdgeS002G021082P08LogH6 := by
  have hBridge1 : q11EdgeS002G021082P08LogY = N3.frac (45803330011) (320681236955) := rfl
  have hInt2 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45803330011 : Int) * (45803330011 : Int) * (102836455734988857672025 : Int) = (2097945040096573260121 : Int) * 320681236955 * 320681236955 := rfl
  have hBridge6 : (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) = N3.frac (2097945040096573260121) (102836455734988857672025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P08LogY ^ 2) = (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) := pow_two q11EdgeS002G021082P08LogY
  have hBridge8 : (q11EdgeS002G021082P08LogY ^ 2) = N3.frac (2097945040096573260121) (102836455734988857672025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G021082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G021082P08LogH5_exact : hsum (q11EdgeS002G021082P08LogY ^ 2) 5 1 = q11EdgeS002G021082P08LogH5 := by
  have hBridge1 : q11EdgeS002G021082P08LogY = N3.frac (45803330011) (320681236955) := rfl
  have hInt2 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45803330011 : Int) * (45803330011 : Int) * (102836455734988857672025 : Int) = (2097945040096573260121 : Int) * 320681236955 * 320681236955 := rfl
  have hBridge6 : (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) = N3.frac (2097945040096573260121) (102836455734988857672025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P08LogY ^ 2) = (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) := pow_two q11EdgeS002G021082P08LogY
  have hBridge8 : (q11EdgeS002G021082P08LogY ^ 2) = N3.frac (2097945040096573260121) (102836455734988857672025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2097945040096573260121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 102836455734988857672025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G021082P08LogY ^ 2) * q11EdgeS002G021082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082P08LogY ^ 2) * q11EdgeS002G021082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082P08LogY ^ 2) * q11EdgeS002G021082P08LogH6)) = q11EdgeS002G021082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P08LogY ^ 2) 5 0 q11EdgeS002G021082P08LogH6 q11EdgeS002G021082P08LogH5 q11EdgeS002G021082P08LogH6_exact hBridge32
theorem q11EdgeS002G021082P08LogH4_exact : hsum (q11EdgeS002G021082P08LogY ^ 2) 4 2 = q11EdgeS002G021082P08LogH4 := by
  have hBridge1 : q11EdgeS002G021082P08LogY = N3.frac (45803330011) (320681236955) := rfl
  have hInt2 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45803330011 : Int) * (45803330011 : Int) * (102836455734988857672025 : Int) = (2097945040096573260121 : Int) * 320681236955 * 320681236955 := rfl
  have hBridge6 : (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) = N3.frac (2097945040096573260121) (102836455734988857672025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P08LogY ^ 2) = (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) := pow_two q11EdgeS002G021082P08LogY
  have hBridge8 : (q11EdgeS002G021082P08LogY ^ 2) = N3.frac (2097945040096573260121) (102836455734988857672025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P08LogH4 = N3.frac (1150082518445746593733364) (10180809117763896909530475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1131201013084877434392275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2097945040096573260121 : Int) * (1 : Int) * (1131201013084877434392275 : Int) = (2097945040096573260121 : Int) * 102836455734988857672025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G021082P08LogY ^ 2) * q11EdgeS002G021082P08LogH5) = N3.frac (2097945040096573260121) (1131201013084877434392275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1131201013084877434392275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10180809117763896909530475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1131201013084877434392275 + (2097945040096573260121 : Int) * 9) * (10180809117763896909530475 : Int) = (1150082518445746593733364 : Int) * 9 * 1131201013084877434392275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082P08LogY ^ 2) * q11EdgeS002G021082P08LogH5)) = N3.frac (1150082518445746593733364) (10180809117763896909530475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10180809117763896909530475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10180809117763896909530475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1150082518445746593733364 : Int) * 10180809117763896909530475 = (1150082518445746593733364 : Int) * 10180809117763896909530475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082P08LogY ^ 2) * q11EdgeS002G021082P08LogH5)) = q11EdgeS002G021082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P08LogY ^ 2) 4 1 q11EdgeS002G021082P08LogH5 q11EdgeS002G021082P08LogH4 q11EdgeS002G021082P08LogH5_exact hBridge32
theorem q11EdgeS002G021082P08LogH3_exact : hsum (q11EdgeS002G021082P08LogY ^ 2) 3 3 = q11EdgeS002G021082P08LogH3 := by
  have hBridge1 : q11EdgeS002G021082P08LogY = N3.frac (45803330011) (320681236955) := rfl
  have hInt2 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45803330011 : Int) * (45803330011 : Int) * (102836455734988857672025 : Int) = (2097945040096573260121 : Int) * 320681236955 * 320681236955 := rfl
  have hBridge6 : (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) = N3.frac (2097945040096573260121) (102836455734988857672025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P08LogY ^ 2) = (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) := pow_two q11EdgeS002G021082P08LogY
  have hBridge8 : (q11EdgeS002G021082P08LogY ^ 2) = N3.frac (2097945040096573260121) (102836455734988857672025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P08LogH3 = N3.frac (1063847995592223157359232969902204600634911101183) (7328708283297085641626550973631308332810047233125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P08LogH4 = N3.frac (1150082518445746593733364) (10180809117763896909530475) := rfl
  have hInt19 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10180809117763896909530475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1046958326185297948803792996233044047544292461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2097945040096573260121 : Int) * (1150082518445746593733364 : Int) * (1046958326185297948803792996233044047544292461875 : Int) = (2412809915275029793634281952737221870088377044 : Int) * 102836455734988857672025 * 10180809117763896909530475 := rfl
  have hBridge23 : ((q11EdgeS002G021082P08LogY ^ 2) * q11EdgeS002G021082P08LogH4) = N3.frac (2412809915275029793634281952737221870088377044) (1046958326185297948803792996233044047544292461875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1046958326185297948803792996233044047544292461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7328708283297085641626550973631308332810047233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1046958326185297948803792996233044047544292461875 + (2412809915275029793634281952737221870088377044 : Int) * 7) * (7328708283297085641626550973631308332810047233125 : Int) = (1063847995592223157359232969902204600634911101183 : Int) * 7 * 1046958326185297948803792996233044047544292461875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082P08LogY ^ 2) * q11EdgeS002G021082P08LogH4)) = N3.frac (1063847995592223157359232969902204600634911101183) (7328708283297085641626550973631308332810047233125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7328708283297085641626550973631308332810047233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7328708283297085641626550973631308332810047233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1063847995592223157359232969902204600634911101183 : Int) * 7328708283297085641626550973631308332810047233125 = (1063847995592223157359232969902204600634911101183 : Int) * 7328708283297085641626550973631308332810047233125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082P08LogY ^ 2) * q11EdgeS002G021082P08LogH4)) = q11EdgeS002G021082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P08LogY ^ 2) 3 2 q11EdgeS002G021082P08LogH4 q11EdgeS002G021082P08LogH3 q11EdgeS002G021082P08LogH4_exact hBridge32
theorem q11EdgeS002G021082P08LogH2_exact : hsum (q11EdgeS002G021082P08LogY ^ 2) 2 4 = q11EdgeS002G021082P08LogH2 := by
  have hBridge1 : q11EdgeS002G021082P08LogY = N3.frac (45803330011) (320681236955) := rfl
  have hInt2 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45803330011 : Int) * (45803330011 : Int) * (102836455734988857672025 : Int) = (2097945040096573260121 : Int) * 320681236955 * 320681236955 := rfl
  have hBridge6 : (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) = N3.frac (2097945040096573260121) (102836455734988857672025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P08LogY ^ 2) = (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) := pow_two q11EdgeS002G021082P08LogY
  have hBridge8 : (q11EdgeS002G021082P08LogY ^ 2) = N3.frac (2097945040096573260121) (102836455734988857672025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P08LogH2 = N3.frac (152963571619754771418423931987426437594758760532065444818293912402988768) (753658384969926928568307287257976525233740814838345768222228279965828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P08LogH3 = N3.frac (1063847995592223157359232969902204600634911101183) (7328708283297085641626550973631308332810047233125) := rfl
  have hInt19 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7328708283297085641626550973631308332810047233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (753658384969926928568307287257976525233740814838345768222228279965828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2097945040096573260121 : Int) * (1063847995592223157359232969902204600634911101183 : Int) * (753658384969926928568307287257976525233740814838345768222228279965828125 : Int) = (2231894625769385704762474535831132548010597564396291173848256409823143 : Int) * 102836455734988857672025 * 7328708283297085641626550973631308332810047233125 := rfl
  have hBridge23 : ((q11EdgeS002G021082P08LogY ^ 2) * q11EdgeS002G021082P08LogH3) = N3.frac (2231894625769385704762474535831132548010597564396291173848256409823143) (753658384969926928568307287257976525233740814838345768222228279965828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (753658384969926928568307287257976525233740814838345768222228279965828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (753658384969926928568307287257976525233740814838345768222228279965828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 753658384969926928568307287257976525233740814838345768222228279965828125 + (2231894625769385704762474535831132548010597564396291173848256409823143 : Int) * 5) * (753658384969926928568307287257976525233740814838345768222228279965828125 : Int) = (152963571619754771418423931987426437594758760532065444818293912402988768 : Int) * 5 * 753658384969926928568307287257976525233740814838345768222228279965828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082P08LogY ^ 2) * q11EdgeS002G021082P08LogH3)) = N3.frac (152963571619754771418423931987426437594758760532065444818293912402988768) (753658384969926928568307287257976525233740814838345768222228279965828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (753658384969926928568307287257976525233740814838345768222228279965828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (753658384969926928568307287257976525233740814838345768222228279965828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152963571619754771418423931987426437594758760532065444818293912402988768 : Int) * 753658384969926928568307287257976525233740814838345768222228279965828125 = (152963571619754771418423931987426437594758760532065444818293912402988768 : Int) * 753658384969926928568307287257976525233740814838345768222228279965828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082P08LogY ^ 2) * q11EdgeS002G021082P08LogH3)) = q11EdgeS002G021082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P08LogY ^ 2) 2 3 q11EdgeS002G021082P08LogH3 q11EdgeS002G021082P08LogH2 q11EdgeS002G021082P08LogH3_exact hBridge32
theorem q11EdgeS002G021082P08LogH1_exact : hsum (q11EdgeS002G021082P08LogY ^ 2) 1 5 = q11EdgeS002G021082P08LogH1 := by
  have hBridge1 : q11EdgeS002G021082P08LogY = N3.frac (45803330011) (320681236955) := rfl
  have hInt2 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45803330011 : Int) * (45803330011 : Int) * (102836455734988857672025 : Int) = (2097945040096573260121 : Int) * 320681236955 * 320681236955 := rfl
  have hBridge6 : (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) = N3.frac (2097945040096573260121) (102836455734988857672025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P08LogY ^ 2) = (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) := pow_two q11EdgeS002G021082P08LogY
  have hBridge8 : (q11EdgeS002G021082P08LogY ^ 2) = N3.frac (2097945040096573260121) (102836455734988857672025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P08LogH1 = N3.frac (26155428214816148941835619888117054316260295991083108995850598639556906066249851174549495555303) (77503557145263082386992795533632939985883486920707370570714675560615085888999847496238770703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P08LogH2 = N3.frac (152963571619754771418423931987426437594758760532065444818293912402988768) (753658384969926928568307287257976525233740814838345768222228279965828125) := rfl
  have hInt19 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (753658384969926928568307287257976525233740814838345768222228279965828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77503557145263082386992795533632939985883486920707370570714675560615085888999847496238770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2097945040096573260121 : Int) * (152963571619754771418423931987426437594758760532065444818293912402988768 : Int) * (77503557145263082386992795533632939985883486920707370570714675560615085888999847496238770703125 : Int) = (320909166395121479504688043572740987632467017513985472279040119351877436583235342469905320928 : Int) * 102836455734988857672025 * 753658384969926928568307287257976525233740814838345768222228279965828125 := rfl
  have hBridge23 : ((q11EdgeS002G021082P08LogY ^ 2) * q11EdgeS002G021082P08LogH2) = N3.frac (320909166395121479504688043572740987632467017513985472279040119351877436583235342469905320928) (77503557145263082386992795533632939985883486920707370570714675560615085888999847496238770703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77503557145263082386992795533632939985883486920707370570714675560615085888999847496238770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77503557145263082386992795533632939985883486920707370570714675560615085888999847496238770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77503557145263082386992795533632939985883486920707370570714675560615085888999847496238770703125 + (320909166395121479504688043572740987632467017513985472279040119351877436583235342469905320928 : Int) * 3) * (77503557145263082386992795533632939985883486920707370570714675560615085888999847496238770703125 : Int) = (26155428214816148941835619888117054316260295991083108995850598639556906066249851174549495555303 : Int) * 3 * 77503557145263082386992795533632939985883486920707370570714675560615085888999847496238770703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082P08LogY ^ 2) * q11EdgeS002G021082P08LogH2)) = N3.frac (26155428214816148941835619888117054316260295991083108995850598639556906066249851174549495555303) (77503557145263082386992795533632939985883486920707370570714675560615085888999847496238770703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77503557145263082386992795533632939985883486920707370570714675560615085888999847496238770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77503557145263082386992795533632939985883486920707370570714675560615085888999847496238770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26155428214816148941835619888117054316260295991083108995850598639556906066249851174549495555303 : Int) * 77503557145263082386992795533632939985883486920707370570714675560615085888999847496238770703125 = (26155428214816148941835619888117054316260295991083108995850598639556906066249851174549495555303 : Int) * 77503557145263082386992795533632939985883486920707370570714675560615085888999847496238770703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082P08LogY ^ 2) * q11EdgeS002G021082P08LogH2)) = q11EdgeS002G021082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P08LogY ^ 2) 1 4 q11EdgeS002G021082P08LogH2 q11EdgeS002G021082P08LogH1 q11EdgeS002G021082P08LogH2_exact hBridge32
theorem q11EdgeS002G021082P08LogH0_exact : hsum (q11EdgeS002G021082P08LogY ^ 2) 0 6 = q11EdgeS002G021082P08LogH0 := by
  have hBridge1 : q11EdgeS002G021082P08LogY = N3.frac (45803330011) (320681236955) := rfl
  have hInt2 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45803330011 : Int) * (45803330011 : Int) * (102836455734988857672025 : Int) = (2097945040096573260121 : Int) * 320681236955 * 320681236955 := rfl
  have hBridge6 : (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) = N3.frac (2097945040096573260121) (102836455734988857672025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P08LogY ^ 2) = (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) := pow_two q11EdgeS002G021082P08LogY
  have hBridge8 : (q11EdgeS002G021082P08LogY ^ 2) = N3.frac (2097945040096573260121) (102836455734988857672025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P08LogH0 = N3.frac (8025063774567901875923691951534286116255308162754993947012449742840655657403620134671103089828408094066161569852549788) (7970191123673026366766701081676734216994420874228188762902134276262180823552113850189000891657200813709789959892578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P08LogH1 = N3.frac (26155428214816148941835619888117054316260295991083108995850598639556906066249851174549495555303) (77503557145263082386992795533632939985883486920707370570714675560615085888999847496238770703125) := rfl
  have hInt19 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77503557145263082386992795533632939985883486920707370570714675560615085888999847496238770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7970191123673026366766701081676734216994420874228188762902134276262180823552113850189000891657200813709789959892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2097945040096573260121 : Int) * (26155428214816148941835619888117054316260295991083108995850598639556906066249851174549495555303 : Int) * (7970191123673026366766701081676734216994420874228188762902134276262180823552113850189000891657200813709789959892578125 : Int) = (54872650894875509156990869857551899260887288526805184110315466578474833851506284482102198171207280356371609959971663 : Int) * 102836455734988857672025 * 77503557145263082386992795533632939985883486920707370570714675560615085888999847496238770703125 := rfl
  have hBridge23 : ((q11EdgeS002G021082P08LogY ^ 2) * q11EdgeS002G021082P08LogH1) = N3.frac (54872650894875509156990869857551899260887288526805184110315466578474833851506284482102198171207280356371609959971663) (7970191123673026366766701081676734216994420874228188762902134276262180823552113850189000891657200813709789959892578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7970191123673026366766701081676734216994420874228188762902134276262180823552113850189000891657200813709789959892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7970191123673026366766701081676734216994420874228188762902134276262180823552113850189000891657200813709789959892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7970191123673026366766701081676734216994420874228188762902134276262180823552113850189000891657200813709789959892578125 + (54872650894875509156990869857551899260887288526805184110315466578474833851506284482102198171207280356371609959971663 : Int) * 1) * (7970191123673026366766701081676734216994420874228188762902134276262180823552113850189000891657200813709789959892578125 : Int) = (8025063774567901875923691951534286116255308162754993947012449742840655657403620134671103089828408094066161569852549788 : Int) * 1 * 7970191123673026366766701081676734216994420874228188762902134276262180823552113850189000891657200813709789959892578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082P08LogY ^ 2) * q11EdgeS002G021082P08LogH1)) = N3.frac (8025063774567901875923691951534286116255308162754993947012449742840655657403620134671103089828408094066161569852549788) (7970191123673026366766701081676734216994420874228188762902134276262180823552113850189000891657200813709789959892578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7970191123673026366766701081676734216994420874228188762902134276262180823552113850189000891657200813709789959892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7970191123673026366766701081676734216994420874228188762902134276262180823552113850189000891657200813709789959892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8025063774567901875923691951534286116255308162754993947012449742840655657403620134671103089828408094066161569852549788 : Int) * 7970191123673026366766701081676734216994420874228188762902134276262180823552113850189000891657200813709789959892578125 = (8025063774567901875923691951534286116255308162754993947012449742840655657403620134671103089828408094066161569852549788 : Int) * 7970191123673026366766701081676734216994420874228188762902134276262180823552113850189000891657200813709789959892578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082P08LogY ^ 2) * q11EdgeS002G021082P08LogH1)) = q11EdgeS002G021082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P08LogY ^ 2) 0 5 q11EdgeS002G021082P08LogH1 q11EdgeS002G021082P08LogH0 q11EdgeS002G021082P08LogH1_exact hBridge32
theorem q11EdgeS002G021082P08LogP0_exact : (q11EdgeS002G021082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G021082P08LogP0 := by
  have hBridge1 : q11EdgeS002G021082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G021082P08LogP1_exact : (q11EdgeS002G021082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G021082P08LogP1 := by
  have hBridge1 : q11EdgeS002G021082P08LogP1 = N3.frac (2097945040096573260121) (102836455734988857672025) := rfl
  have hBridge2 : q11EdgeS002G021082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082P08LogY = N3.frac (45803330011) (320681236955) := rfl
  have hInt4 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45803330011 : Int) * (45803330011 : Int) * (102836455734988857672025 : Int) = (2097945040096573260121 : Int) * 320681236955 * 320681236955 := rfl
  have hBridge8 : (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) = N3.frac (2097945040096573260121) (102836455734988857672025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P08LogY ^ 2) = (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) := pow_two q11EdgeS002G021082P08LogY
  have hBridge10 : (q11EdgeS002G021082P08LogY ^ 2) = N3.frac (2097945040096573260121) (102836455734988857672025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2097945040096573260121 : Int) * (102836455734988857672025 : Int) = (2097945040096573260121 : Int) * 1 * 102836455734988857672025 := rfl
  have hBridge15 : (q11EdgeS002G021082P08LogP0 * (q11EdgeS002G021082P08LogY ^ 2)) = N3.frac (2097945040096573260121) (102836455734988857672025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2097945040096573260121 : Int) * 102836455734988857672025 = (2097945040096573260121 : Int) * 102836455734988857672025 := rfl
  have hBridge19 : (q11EdgeS002G021082P08LogP0 * (q11EdgeS002G021082P08LogY ^ 2)) = q11EdgeS002G021082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P08LogY ^ 2) 0 q11EdgeS002G021082P08LogP0 q11EdgeS002G021082P08LogP1 q11EdgeS002G021082P08LogP0_exact hBridge19
theorem q11EdgeS002G021082P08LogP2_exact : (q11EdgeS002G021082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G021082P08LogP2 := by
  have hBridge1 : q11EdgeS002G021082P08LogP2 = N3.frac (4401373391265812384144289894250398328934641) (10575336628134322715189828244778222702467600625) := rfl
  have hBridge2 : q11EdgeS002G021082P08LogP1 = N3.frac (2097945040096573260121) (102836455734988857672025) := rfl
  have hBridge3 : q11EdgeS002G021082P08LogY = N3.frac (45803330011) (320681236955) := rfl
  have hInt4 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45803330011 : Int) * (45803330011 : Int) * (102836455734988857672025 : Int) = (2097945040096573260121 : Int) * 320681236955 * 320681236955 := rfl
  have hBridge8 : (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) = N3.frac (2097945040096573260121) (102836455734988857672025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P08LogY ^ 2) = (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) := pow_two q11EdgeS002G021082P08LogY
  have hBridge10 : (q11EdgeS002G021082P08LogY ^ 2) = N3.frac (2097945040096573260121) (102836455734988857672025) := hBridge9.trans hBridge8
  have hInt11 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10575336628134322715189828244778222702467600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2097945040096573260121 : Int) * (2097945040096573260121 : Int) * (10575336628134322715189828244778222702467600625 : Int) = (4401373391265812384144289894250398328934641 : Int) * 102836455734988857672025 * 102836455734988857672025 := rfl
  have hBridge15 : (q11EdgeS002G021082P08LogP1 * (q11EdgeS002G021082P08LogY ^ 2)) = N3.frac (4401373391265812384144289894250398328934641) (10575336628134322715189828244778222702467600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10575336628134322715189828244778222702467600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10575336628134322715189828244778222702467600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4401373391265812384144289894250398328934641 : Int) * 10575336628134322715189828244778222702467600625 = (4401373391265812384144289894250398328934641 : Int) * 10575336628134322715189828244778222702467600625 := rfl
  have hBridge19 : (q11EdgeS002G021082P08LogP1 * (q11EdgeS002G021082P08LogY ^ 2)) = q11EdgeS002G021082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P08LogY ^ 2) 1 q11EdgeS002G021082P08LogP1 q11EdgeS002G021082P08LogP2 q11EdgeS002G021082P08LogP1_exact hBridge19
theorem q11EdgeS002G021082P08LogP3_exact : (q11EdgeS002G021082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G021082P08LogP3 := by
  have hBridge1 : q11EdgeS002G021082P08LogP3 = N3.frac (9233839475819145390290448836793097376166993870258708806100751561) (1087530137041741599665667081180341306253594249405982349527024935015625) := rfl
  have hBridge2 : q11EdgeS002G021082P08LogP2 = N3.frac (4401373391265812384144289894250398328934641) (10575336628134322715189828244778222702467600625) := rfl
  have hBridge3 : q11EdgeS002G021082P08LogY = N3.frac (45803330011) (320681236955) := rfl
  have hInt4 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45803330011 : Int) * (45803330011 : Int) * (102836455734988857672025 : Int) = (2097945040096573260121 : Int) * 320681236955 * 320681236955 := rfl
  have hBridge8 : (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) = N3.frac (2097945040096573260121) (102836455734988857672025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P08LogY ^ 2) = (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) := pow_two q11EdgeS002G021082P08LogY
  have hBridge10 : (q11EdgeS002G021082P08LogY ^ 2) = N3.frac (2097945040096573260121) (102836455734988857672025) := hBridge9.trans hBridge8
  have hInt11 : (10575336628134322715189828244778222702467600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1087530137041741599665667081180341306253594249405982349527024935015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4401373391265812384144289894250398328934641 : Int) * (2097945040096573260121 : Int) * (1087530137041741599665667081180341306253594249405982349527024935015625 : Int) = (9233839475819145390290448836793097376166993870258708806100751561 : Int) * 10575336628134322715189828244778222702467600625 * 102836455734988857672025 := rfl
  have hBridge15 : (q11EdgeS002G021082P08LogP2 * (q11EdgeS002G021082P08LogY ^ 2)) = N3.frac (9233839475819145390290448836793097376166993870258708806100751561) (1087530137041741599665667081180341306253594249405982349527024935015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1087530137041741599665667081180341306253594249405982349527024935015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1087530137041741599665667081180341306253594249405982349527024935015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9233839475819145390290448836793097376166993870258708806100751561 : Int) * 1087530137041741599665667081180341306253594249405982349527024935015625 = (9233839475819145390290448836793097376166993870258708806100751561 : Int) * 1087530137041741599665667081180341306253594249405982349527024935015625 := rfl
  have hBridge19 : (q11EdgeS002G021082P08LogP2 * (q11EdgeS002G021082P08LogY ^ 2)) = q11EdgeS002G021082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P08LogY ^ 2) 2 q11EdgeS002G021082P08LogP2 q11EdgeS002G021082P08LogP3 q11EdgeS002G021082P08LogP2_exact hBridge19
theorem q11EdgeS002G021082P08LogP4_exact : (q11EdgeS002G021082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G021082P08LogP4 := by
  have hBridge1 : q11EdgeS002G021082P08LogP4 = N3.frac (19372087729342717990212551913852285729824020670185519341530500288769368672234049798881) (111837744798359426243856847811880144279774151400732136465677742511710080647907427844500390625) := rfl
  have hBridge2 : q11EdgeS002G021082P08LogP3 = N3.frac (9233839475819145390290448836793097376166993870258708806100751561) (1087530137041741599665667081180341306253594249405982349527024935015625) := rfl
  have hBridge3 : q11EdgeS002G021082P08LogY = N3.frac (45803330011) (320681236955) := rfl
  have hInt4 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45803330011 : Int) * (45803330011 : Int) * (102836455734988857672025 : Int) = (2097945040096573260121 : Int) * 320681236955 * 320681236955 := rfl
  have hBridge8 : (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) = N3.frac (2097945040096573260121) (102836455734988857672025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P08LogY ^ 2) = (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) := pow_two q11EdgeS002G021082P08LogY
  have hBridge10 : (q11EdgeS002G021082P08LogY ^ 2) = N3.frac (2097945040096573260121) (102836455734988857672025) := hBridge9.trans hBridge8
  have hInt11 : (1087530137041741599665667081180341306253594249405982349527024935015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (111837744798359426243856847811880144279774151400732136465677742511710080647907427844500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9233839475819145390290448836793097376166993870258708806100751561 : Int) * (2097945040096573260121 : Int) * (111837744798359426243856847811880144279774151400732136465677742511710080647907427844500390625 : Int) = (19372087729342717990212551913852285729824020670185519341530500288769368672234049798881 : Int) * 1087530137041741599665667081180341306253594249405982349527024935015625 * 102836455734988857672025 := rfl
  have hBridge15 : (q11EdgeS002G021082P08LogP3 * (q11EdgeS002G021082P08LogY ^ 2)) = N3.frac (19372087729342717990212551913852285729824020670185519341530500288769368672234049798881) (111837744798359426243856847811880144279774151400732136465677742511710080647907427844500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (111837744798359426243856847811880144279774151400732136465677742511710080647907427844500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (111837744798359426243856847811880144279774151400732136465677742511710080647907427844500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19372087729342717990212551913852285729824020670185519341530500288769368672234049798881 : Int) * 111837744798359426243856847811880144279774151400732136465677742511710080647907427844500390625 = (19372087729342717990212551913852285729824020670185519341530500288769368672234049798881 : Int) * 111837744798359426243856847811880144279774151400732136465677742511710080647907427844500390625 := rfl
  have hBridge19 : (q11EdgeS002G021082P08LogP3 * (q11EdgeS002G021082P08LogY ^ 2)) = q11EdgeS002G021082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P08LogY ^ 2) 3 q11EdgeS002G021082P08LogP3 q11EdgeS002G021082P08LogP4 q11EdgeS002G021082P08LogP3_exact hBridge19
theorem q11EdgeS002G021082P08LogP5_exact : (q11EdgeS002G021082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G021082P08LogP5 := by
  have hBridge1 : q11EdgeS002G021082P08LogP5 = N3.frac (40641575368090243335057838382234853247602757410829897658123885998239366352487400350435998781660602547724601) (11500997292457469504713854374713902189025138346649623034490814251460578388964089249911978198639539413722640634765625) := rfl
  have hBridge2 : q11EdgeS002G021082P08LogP4 = N3.frac (19372087729342717990212551913852285729824020670185519341530500288769368672234049798881) (111837744798359426243856847811880144279774151400732136465677742511710080647907427844500390625) := rfl
  have hBridge3 : q11EdgeS002G021082P08LogY = N3.frac (45803330011) (320681236955) := rfl
  have hInt4 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45803330011 : Int) * (45803330011 : Int) * (102836455734988857672025 : Int) = (2097945040096573260121 : Int) * 320681236955 * 320681236955 := rfl
  have hBridge8 : (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) = N3.frac (2097945040096573260121) (102836455734988857672025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P08LogY ^ 2) = (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) := pow_two q11EdgeS002G021082P08LogY
  have hBridge10 : (q11EdgeS002G021082P08LogY ^ 2) = N3.frac (2097945040096573260121) (102836455734988857672025) := hBridge9.trans hBridge8
  have hInt11 : (111837744798359426243856847811880144279774151400732136465677742511710080647907427844500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11500997292457469504713854374713902189025138346649623034490814251460578388964089249911978198639539413722640634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19372087729342717990212551913852285729824020670185519341530500288769368672234049798881 : Int) * (2097945040096573260121 : Int) * (11500997292457469504713854374713902189025138346649623034490814251460578388964089249911978198639539413722640634765625 : Int) = (40641575368090243335057838382234853247602757410829897658123885998239366352487400350435998781660602547724601 : Int) * 111837744798359426243856847811880144279774151400732136465677742511710080647907427844500390625 * 102836455734988857672025 := rfl
  have hBridge15 : (q11EdgeS002G021082P08LogP4 * (q11EdgeS002G021082P08LogY ^ 2)) = N3.frac (40641575368090243335057838382234853247602757410829897658123885998239366352487400350435998781660602547724601) (11500997292457469504713854374713902189025138346649623034490814251460578388964089249911978198639539413722640634765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11500997292457469504713854374713902189025138346649623034490814251460578388964089249911978198639539413722640634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11500997292457469504713854374713902189025138346649623034490814251460578388964089249911978198639539413722640634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40641575368090243335057838382234853247602757410829897658123885998239366352487400350435998781660602547724601 : Int) * 11500997292457469504713854374713902189025138346649623034490814251460578388964089249911978198639539413722640634765625 = (40641575368090243335057838382234853247602757410829897658123885998239366352487400350435998781660602547724601 : Int) * 11500997292457469504713854374713902189025138346649623034490814251460578388964089249911978198639539413722640634765625 := rfl
  have hBridge19 : (q11EdgeS002G021082P08LogP4 * (q11EdgeS002G021082P08LogY ^ 2)) = q11EdgeS002G021082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P08LogY ^ 2) 4 q11EdgeS002G021082P08LogP4 q11EdgeS002G021082P08LogP5 q11EdgeS002G021082P08LogP4_exact hBridge19
theorem q11EdgeS002G021082P08LogP6_exact : (q11EdgeS002G021082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G021082P08LogP6 := by
  have hBridge1 : q11EdgeS002G021082P08LogP6 = N3.frac (85263791465195989706927455539729961670603641108366828786681558504553534143295153302472446170848626344513938408108043209043936721) (1182721798974029264207746511127542223176833791542502856203872878692172517204688598765969463667760341139105893757436860534473754218994140625) := rfl
  have hBridge2 : q11EdgeS002G021082P08LogP5 = N3.frac (40641575368090243335057838382234853247602757410829897658123885998239366352487400350435998781660602547724601) (11500997292457469504713854374713902189025138346649623034490814251460578388964089249911978198639539413722640634765625) := rfl
  have hBridge3 : q11EdgeS002G021082P08LogY = N3.frac (45803330011) (320681236955) := rfl
  have hInt4 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45803330011 : Int) * (45803330011 : Int) * (102836455734988857672025 : Int) = (2097945040096573260121 : Int) * 320681236955 * 320681236955 := rfl
  have hBridge8 : (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) = N3.frac (2097945040096573260121) (102836455734988857672025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P08LogY ^ 2) = (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) := pow_two q11EdgeS002G021082P08LogY
  have hBridge10 : (q11EdgeS002G021082P08LogY ^ 2) = N3.frac (2097945040096573260121) (102836455734988857672025) := hBridge9.trans hBridge8
  have hInt11 : (11500997292457469504713854374713902189025138346649623034490814251460578388964089249911978198639539413722640634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1182721798974029264207746511127542223176833791542502856203872878692172517204688598765969463667760341139105893757436860534473754218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40641575368090243335057838382234853247602757410829897658123885998239366352487400350435998781660602547724601 : Int) * (2097945040096573260121 : Int) * (1182721798974029264207746511127542223176833791542502856203872878692172517204688598765969463667760341139105893757436860534473754218994140625 : Int) = (85263791465195989706927455539729961670603641108366828786681558504553534143295153302472446170848626344513938408108043209043936721 : Int) * 11500997292457469504713854374713902189025138346649623034490814251460578388964089249911978198639539413722640634765625 * 102836455734988857672025 := rfl
  have hBridge15 : (q11EdgeS002G021082P08LogP5 * (q11EdgeS002G021082P08LogY ^ 2)) = N3.frac (85263791465195989706927455539729961670603641108366828786681558504553534143295153302472446170848626344513938408108043209043936721) (1182721798974029264207746511127542223176833791542502856203872878692172517204688598765969463667760341139105893757436860534473754218994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1182721798974029264207746511127542223176833791542502856203872878692172517204688598765969463667760341139105893757436860534473754218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1182721798974029264207746511127542223176833791542502856203872878692172517204688598765969463667760341139105893757436860534473754218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85263791465195989706927455539729961670603641108366828786681558504553534143295153302472446170848626344513938408108043209043936721 : Int) * 1182721798974029264207746511127542223176833791542502856203872878692172517204688598765969463667760341139105893757436860534473754218994140625 = (85263791465195989706927455539729961670603641108366828786681558504553534143295153302472446170848626344513938408108043209043936721 : Int) * 1182721798974029264207746511127542223176833791542502856203872878692172517204688598765969463667760341139105893757436860534473754218994140625 := rfl
  have hBridge19 : (q11EdgeS002G021082P08LogP5 * (q11EdgeS002G021082P08LogY ^ 2)) = q11EdgeS002G021082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P08LogY ^ 2) 5 q11EdgeS002G021082P08LogP5 q11EdgeS002G021082P08LogP6 q11EdgeS002G021082P08LogP5_exact hBridge19
def q11EdgeS002G021082P08LogPositive : QI := ⟨((158125927667 : Rat) / 549755813888), ((158125927691 : Rat) / 549755813888)⟩
theorem q11EdgeS002G021082P08LogPositive_exact : logPos q11EdgeS002G021082P08LogArgument q11EdgeS002G021082P08LogK = q11EdgeS002G021082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G021082P08LogArgument q11EdgeS002G021082P08LogK q11EdgeS002G021082P08LogDown q11EdgeS002G021082P08LogUp q11EdgeS002G021082P08LogY q11EdgeS002G021082P08LogH0 q11EdgeS002G021082P08LogP6 q11EdgeS002G021082P08LogPositive
    q11EdgeS002G021082P08LogDown_exact q11EdgeS002G021082P08LogUp_exact q11EdgeS002G021082P08LogY_exact q11EdgeS002G021082P08LogH0_exact q11EdgeS002G021082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P08LogDown = N3.frac (183242283483) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G021082P08LogUp = N3.frac (1465938267865) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G021082P08LogY = N3.frac (45803330011) (320681236955) := rfl
  have hBridge7 : q11EdgeS002G021082P08LogH0 = N3.frac (8025063774567901875923691951534286116255308162754993947012449742840655657403620134671103089828408094066161569852549788) (7970191123673026366766701081676734216994420874228188762902134276262180823552113850189000891657200813709789959892578125) := rfl
  have hBridge8 : q11EdgeS002G021082P08LogP6 = N3.frac (85263791465195989706927455539729961670603641108366828786681558504553534143295153302472446170848626344513938408108043209043936721) (1182721798974029264207746511127542223176833791542502856203872878692172517204688598765969463667760341139105893757436860534473754218994140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (183242283483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183242283482 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G021082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (320681236955 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320681236954 rfl
  have hInt15 : (0 : Int) * 320681236955 ≤ (45803330011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45803330011 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G021082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7970191123673026366766701081676734216994420874228188762902134276262180823552113850189000891657200813709789959892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2555890748307227478263075206776831614150544268281368053416687635321259840382572466383596366472229096773287966731591792048974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45803330011 : Int) * (8025063774567901875923691951534286116255308162754993947012449742840655657403620134671103089828408094066161569852549788 : Int) * (2555890748307227478263075206776831614150544268281368053416687635321259840382572466383596366472229096773287966731591792048974609375 : Int) = (367574644425854918550798837909629524764137391309169086693318683096882635663672168454424797768812353295295929252002166549572087668 : Int) * 320681236955 * 7970191123673026366766701081676734216994420874228188762902134276262180823552113850189000891657200813709789959892578125 := rfl
  have hBridge21 : (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogH0) = N3.frac (367574644425854918550798837909629524764137391309169086693318683096882635663672168454424797768812353295295929252002166549572087668) (2555890748307227478263075206776831614150544268281368053416687635321259840382572466383596366472229096773287966731591792048974609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2555890748307227478263075206776831614150544268281368053416687635321259840382572466383596366472229096773287966731591792048974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2555890748307227478263075206776831614150544268281368053416687635321259840382572466383596366472229096773287966731591792048974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (367574644425854918550798837909629524764137391309169086693318683096882635663672168454424797768812353295295929252002166549572087668 : Int) * (2555890748307227478263075206776831614150544268281368053416687635321259840382572466383596366472229096773287966731591792048974609375 : Int) = (735149288851709837101597675819259049528274782618338173386637366193765271327344336908849595537624706590591858504004333099144175336 : Int) * 1 * 2555890748307227478263075206776831614150544268281368053416687635321259840382572466383596366472229096773287966731591792048974609375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogH0)) = N3.frac (735149288851709837101597675819259049528274782618338173386637366193765271327344336908849595537624706590591858504004333099144175336) (2555890748307227478263075206776831614150544268281368053416687635321259840382572466383596366472229096773287966731591792048974609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1182721798974029264207746511127542223176833791542502856203872878692172517204688598765969463667760341139105893757436860534473754218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (379276689468634554366508659281465911897337729972292433384078450400582545493455558777856774168735317350981251732865665166506865922929690971522216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45803330011 : Int) * (85263791465195989706927455539729961670603641108366828786681558504553534143295153302472446170848626344513938408108043209043936721 : Int) * (379276689468634554366508659281465911897337729972292433384078450400582545493455558777856774168735317350981251732865665166506865922929690971522216796875 : Int) = (3905365578469457137340157418922781556223039451264731672161910145751869170581704069689981954197812920383800500295900701247286893430564233931 : Int) * 320681236955 * 1182721798974029264207746511127542223176833791542502856203872878692172517204688598765969463667760341139105893757436860534473754218994140625 := rfl
  have hBridge31 : (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogP6) = N3.frac (3905365578469457137340157418922781556223039451264731672161910145751869170581704069689981954197812920383800500295900701247286893430564233931) (379276689468634554366508659281465911897337729972292433384078450400582545493455558777856774168735317350981251732865665166506865922929690971522216796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (320681236955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (45803330011 : Int) * (45803330011 : Int) * (102836455734988857672025 : Int) = (2097945040096573260121 : Int) * 320681236955 * 320681236955 := rfl
  have hBridge36 : (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) = N3.frac (2097945040096573260121) (102836455734988857672025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G021082P08LogY ^ 2) = (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogY) := pow_two q11EdgeS002G021082P08LogY
  have hBridge38 : (q11EdgeS002G021082P08LogY ^ 2) = N3.frac (2097945040096573260121) (102836455734988857672025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 102836455734988857672025 - (2097945040096573260121 : Int) * 1) * (102836455734988857672025 : Int) = (100738510694892284411904 : Int) * 1 * 102836455734988857672025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G021082P08LogY ^ 2)) = N3.frac (100738510694892284411904) (102836455734988857672025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (379276689468634554366508659281465911897337729972292433384078450400582545493455558777856774168735317350981251732865665166506865922929690971522216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (102836455734988857672025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (371539144997581355252149557311931933387906600127543656691214876021950633391738539986721521866637725848259761807928263100115138755330624716800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (100738510694892284411904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3905365578469457137340157418922781556223039451264731672161910145751869170581704069689981954197812920383800500295900701247286893430564233931 : Int) * 102836455734988857672025 * (371539144997581355252149557311931933387906600127543656691214876021950633391738539986721521866637725848259761807928263100115138755330624716800000000000 : Int) = (3905365578469457137340157418922781556223039451264731672161910145751869170581704069689981954197812920383800500295900701247286893430564233931 : Int) * 379276689468634554366508659281465911897337729972292433384078450400582545493455558777856774168735317350981251732865665166506865922929690971522216796875 * (100738510694892284411904 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogP6) / ((1 : Rat) - (q11EdgeS002G021082P08LogY ^ 2))) = N3.frac (3905365578469457137340157418922781556223039451264731672161910145751869170581704069689981954197812920383800500295900701247286893430564233931) (371539144997581355252149557311931933387906600127543656691214876021950633391738539986721521866637725848259761807928263100115138755330624716800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (371539144997581355252149557311931933387906600127543656691214876021950633391738539986721521866637725848259761807928263100115138755330624716800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (185769572498790677626074778655965966693953300063771828345607438010975316695869269993360760933318862924129880903964131550057569377665312358400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (3905365578469457137340157418922781556223039451264731672161910145751869170581704069689981954197812920383800500295900701247286893430564233931 : Int) * (185769572498790677626074778655965966693953300063771828345607438010975316695869269993360760933318862924129880903964131550057569377665312358400000000000 : Int) = (3905365578469457137340157418922781556223039451264731672161910145751869170581704069689981954197812920383800500295900701247286893430564233931 : Int) * 1 * 371539144997581355252149557311931933387906600127543656691214876021950633391738539986721521866637725848259761807928263100115138755330624716800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogP6) / ((1 : Rat) - (q11EdgeS002G021082P08LogY ^ 2)))) = N3.frac (3905365578469457137340157418922781556223039451264731672161910145751869170581704069689981954197812920383800500295900701247286893430564233931) (185769572498790677626074778655965966693953300063771828345607438010975316695869269993360760933318862924129880903964131550057569377665312358400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS002G021082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS002G021082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS002G021082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G021082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1465938267865 : Int) * 137438953472 - (183242283483 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS002G021082P08LogUp - q11EdgeS002G021082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1465938267864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (183242283483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1465938267864 : Int) = (1 : Int) * 1099511627776 * (183242283483 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G021082P08LogUp - q11EdgeS002G021082P08LogDown) / q11EdgeS002G021082P08LogDown) = N3.frac (1) (1465938267864) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2555890748307227478263075206776831614150544268281368053416687635321259840382572466383596366472229096773287966731591792048974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (185769572498790677626074778655965966693953300063771828345607438010975316695869269993360760933318862924129880903964131550057569377665312358400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6130395892460092361660467695646876900900458902104470335405045454362185450963685909780905110799522476496286069830816341151899789462955307827200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((735149288851709837101597675819259049528274782618338173386637366193765271327344336908849595537624706590591858504004333099144175336 : Int) * 185769572498790677626074778655965966693953300063771828345607438010975316695869269993360760933318862924129880903964131550057569377665312358400000000000 - (3905365578469457137340157418922781556223039451264731672161910145751869170581704069689981954197812920383800500295900701247286893430564233931 : Int) * 2555890748307227478263075206776831614150544268281368053416687635321259840382572466383596366472229096773287966731591792048974609375) * (6130395892460092361660467695646876900900458902104470335405045454362185450963685909780905110799522476496286069830816341151899789462955307827200000000000 : Int) = (1763282011712323618194055227931275369321443104991624271280799850755245207286421755331523344710644854722006172239720825421068837737932023597729233175509 : Int) * 2555890748307227478263075206776831614150544268281368053416687635321259840382572466383596366472229096773287966731591792048974609375 * 185769572498790677626074778655965966693953300063771828345607438010975316695869269993360760933318862924129880903964131550057569377665312358400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogP6) / ((1 : Rat) - (q11EdgeS002G021082P08LogY ^ 2))))) = N3.frac (1763282011712323618194055227931275369321443104991624271280799850755245207286421755331523344710644854722006172239720825421068837737932023597729233175509) (6130395892460092361660467695646876900900458902104470335405045454362185450963685909780905110799522476496286069830816341151899789462955307827200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G021082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6130395892460092361660467695646876900900458902104470335405045454362185450963685909780905110799522476496286069830816341151899789462955307827200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (6130395892460092361660467695646876900900458902104470335405045454362185450963685909780905110799522476496286069830816341151899789462955307827200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1763282011712323618194055227931275369321443104991624271280799850755245207286421755331523344710644854722006172239720825421068837737932023597729233175509 : Int) * 1 + (0 : Int) * 6130395892460092361660467695646876900900458902104470335405045454362185450963685909780905110799522476496286069830816341151899789462955307827200000000000) * (6130395892460092361660467695646876900900458902104470335405045454362185450963685909780905110799522476496286069830816341151899789462955307827200000000000 : Int) = (1763282011712323618194055227931275369321443104991624271280799850755245207286421755331523344710644854722006172239720825421068837737932023597729233175509 : Int) * 6130395892460092361660467695646876900900458902104470335405045454362185450963685909780905110799522476496286069830816341151899789462955307827200000000000 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogP6) / ((1 : Rat) - (q11EdgeS002G021082P08LogY ^ 2))))) + ((q11EdgeS002G021082P08LogK : Rat) * L2.lo)) = N3.frac (1763282011712323618194055227931275369321443104991624271280799850755245207286421755331523344710644854722006172239720825421068837737932023597729233175509) (6130395892460092361660467695646876900900458902104470335405045454362185450963685909780905110799522476496286069830816341151899789462955307827200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2555890748307227478263075206776831614150544268281368053416687635321259840382572466383596366472229096773287966731591792048974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (185769572498790677626074778655965966693953300063771828345607438010975316695869269993360760933318862924129880903964131550057569377665312358400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (175154168356002638904584791304196482882870254345842009583001298696062441456105311708025860308557785042751030566594752604339993984655865937920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((735149288851709837101597675819259049528274782618338173386637366193765271327344336908849595537624706590591858504004333099144175336 : Int) * 185769572498790677626074778655965966693953300063771828345607438010975316695869269993360760933318862924129880903964131550057569377665312358400000000000 + (3905365578469457137340157418922781556223039451264731672161910145751869170581704069689981954197812920383800500295900701247286893430564233931 : Int) * 2555890748307227478263075206776831614150544268281368053416687635321259840382572466383596366472229096773287966731591792048974609375) * (175154168356002638904584791304196482882870254345842009583001298696062441456105311708025860308557785042751030566594752604339993984655865937920000000000 : Int) = (50379486056287935610658268542735021684867048220066996430407775460512322197315574873997594666005247534258909285287190241159950972007227387547042074713 : Int) * 2555890748307227478263075206776831614150544268281368053416687635321259840382572466383596366472229096773287966731591792048974609375 * 185769572498790677626074778655965966693953300063771828345607438010975316695869269993360760933318862924129880903964131550057569377665312358400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogP6) / ((1 : Rat) - (q11EdgeS002G021082P08LogY ^ 2))))) = N3.frac (50379486056287935610658268542735021684867048220066996430407775460512322197315574873997594666005247534258909285287190241159950972007227387547042074713) (175154168356002638904584791304196482882870254345842009583001298696062441456105311708025860308557785042751030566594752604339993984655865937920000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (175154168356002638904584791304196482882870254345842009583001298696062441456105311708025860308557785042751030566594752604339993984655865937920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1465938267864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1226079178492018472332093539129375380180091780420894067081009090872437090192737181956181022159904495299257213966163268230379957892591061565440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((50379486056287935610658268542735021684867048220066996430407775460512322197315574873997594666005247534258909285287190241159950972007227387547042074713 : Int) * 1465938267864 + (1 : Int) * 175154168356002638904584791304196482882870254345842009583001298696062441456105311708025860308557785042751030566594752604339993984655865937920000000000) * (1226079178492018472332093539129375380180091780420894067081009090872437090192737181956181022159904495299257213966163268230379957892591061565440000000000 : Int) = (352656402394851927726122432894731624852926094062623297180692045436200644292016824915542121052243788418659043462752113855243658537907534857789294522991 : Int) * 175154168356002638904584791304196482882870254345842009583001298696062441456105311708025860308557785042751030566594752604339993984655865937920000000000 * 1465938267864 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogP6) / ((1 : Rat) - (q11EdgeS002G021082P08LogY ^ 2))))) + ((q11EdgeS002G021082P08LogUp - q11EdgeS002G021082P08LogDown) / q11EdgeS002G021082P08LogDown)) = N3.frac (352656402394851927726122432894731624852926094062623297180692045436200644292016824915542121052243788418659043462752113855243658537907534857789294522991) (1226079178492018472332093539129375380180091780420894067081009090872437090192737181956181022159904495299257213966163268230379957892591061565440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G021082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1226079178492018472332093539129375380180091780420894067081009090872437090192737181956181022159904495299257213966163268230379957892591061565440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1226079178492018472332093539129375380180091780420894067081009090872437090192737181956181022159904495299257213966163268230379957892591061565440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((352656402394851927726122432894731624852926094062623297180692045436200644292016824915542121052243788418659043462752113855243658537907534857789294522991 : Int) * 1 + (0 : Int) * 1226079178492018472332093539129375380180091780420894067081009090872437090192737181956181022159904495299257213966163268230379957892591061565440000000000) * (1226079178492018472332093539129375380180091780420894067081009090872437090192737181956181022159904495299257213966163268230379957892591061565440000000000 : Int) = (352656402394851927726122432894731624852926094062623297180692045436200644292016824915542121052243788418659043462752113855243658537907534857789294522991 : Int) * 1226079178492018472332093539129375380180091780420894067081009090872437090192737181956181022159904495299257213966163268230379957892591061565440000000000 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogP6) / ((1 : Rat) - (q11EdgeS002G021082P08LogY ^ 2))))) + ((q11EdgeS002G021082P08LogUp - q11EdgeS002G021082P08LogDown) / q11EdgeS002G021082P08LogDown)) + ((q11EdgeS002G021082P08LogK : Rat) * L2.hi)) = N3.frac (352656402394851927726122432894731624852926094062623297180692045436200644292016824915542121052243788418659043462752113855243658537907534857789294522991) (1226079178492018472332093539129375380180091780420894067081009090872437090192737181956181022159904495299257213966163268230379957892591061565440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (6130395892460092361660467695646876900900458902104470335405045454362185450963685909780905110799522476496286069830816341151899789462955307827200000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (316251855334 : Int) * 6130395892460092361660467695646876900900458902104470335405045454362185450963685909780905110799522476496286069830816341151899789462955307827200000000000 ≤ (1763282011712323618194055227931275369321443104991624271280799850755245207286421755331523344710644854722006172239720825421068837737932023597729233175509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3519887551710955398662827169837297908157052694931158952513348355268972839577460532393260616847169063199717065431915250478457402901820715819362087337984 rfl
  have hInt114 : (1763282011712323618194055227931275369321443104991624271280799850755245207286421755331523344710644854722006172239720825421068837737932023597729233175509 : Int) * 1099511627776 < ((316251855334 : Int)+1) * 6130395892460092361660467695646876900900458902104470335405045454362185450963685909780905110799522476496286069830816341151899789462955307827200000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2610508340749136962997640525809578992743406207173311382891697099093212611386225377387644493952353413296569004398901090673442386561134592007837912662015 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogP6) / ((1 : Rat) - (q11EdgeS002G021082P08LogY ^ 2))))) + ((q11EdgeS002G021082P08LogK : Rat) * L2.lo))) = N3.frac (316251855334) 1099511627776 := root129_rdn_cert (316251855334 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1226079178492018472332093539129375380180091780420894067081009090872437090192737181956181022159904495299257213966163268230379957892591061565440000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((316251855382 : Int)-1) * 1226079178492018472332093539129375380180091780420894067081009090872437090192737181956181022159904495299257213966163268230379957892591061565440000000000 < (352656402394851927726122432894731624852926094062623297180692045436200644292016824915542121052243788418659043462752113855243658537907534857789294522991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 678596161890586767048009115129866802445232550618702657595660595801409560319267940473333037232255100925668997935403597987655918896569546167875866198015 rfl
  have hInt118 : (352656402394851927726122432894731624852926094062623297180692045436200644292016824915542121052243788418659043462752113855243658537907534857789294522991 : Int) * 1099511627776 ≤ (316251855382 : Int) * 1226079178492018472332093539129375380180091780420894067081009090872437090192737181956181022159904495299257213966163268230379957892591061565440000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 547483016601431705284084423999508577734859229802191409485348495071027529873469241482847984927649394373588216030759670242724038996021515397564133801984 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogP6) / ((1 : Rat) - (q11EdgeS002G021082P08LogY ^ 2))))) + ((q11EdgeS002G021082P08LogUp - q11EdgeS002G021082P08LogDown) / q11EdgeS002G021082P08LogDown)) + ((q11EdgeS002G021082P08LogK : Rat) * L2.hi))) = N3.frac (316251855382) 1099511627776 := root129_rup_cert (316251855382 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G021082P08LogPositive.lo = N3.frac (158125927667) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G021082P08LogPositive.hi = N3.frac (158125927691) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (316251855334 : Int) * 549755813888 = (158125927667 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogP6) / ((1 : Rat) - (q11EdgeS002G021082P08LogY ^ 2))))) + ((q11EdgeS002G021082P08LogK : Rat) * L2.lo))) = q11EdgeS002G021082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (316251855382 : Int) * 549755813888 = (158125927691 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082P08LogY * q11EdgeS002G021082P08LogP6) / ((1 : Rat) - (q11EdgeS002G021082P08LogY ^ 2))))) + ((q11EdgeS002G021082P08LogUp - q11EdgeS002G021082P08LogDown) / q11EdgeS002G021082P08LogDown)) + ((q11EdgeS002G021082P08LogK : Rat) * L2.hi))) = q11EdgeS002G021082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G021082P08LogValue : QI := ⟨((158125927667 : Rat) / 549755813888), ((158125927691 : Rat) / 549755813888)⟩
theorem q11EdgeS002G021082P08LogValue_exact : logI q11EdgeS002G021082P08LogArgument = q11EdgeS002G021082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G021082P08LogArgument q11EdgeS002G021082P08LogK q11EdgeS002G021082P08LogPositive q11EdgeS002G021082P08LogValue q11EdgeS002G021082P08LogK_exact q11EdgeS002G021082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P08LogArgument = N3.frac (33738464689662899136539975070269793902404241) (25305181700208447147234873291750756025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25305181700208447147234873291750756025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25305181700208447147234873291750756024999999 rfl
  have hInt7 : (0 : Int) * 25305181700208447147234873291750756025000000 < (33738464689662899136539975070269793902404241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33738464689662899136539975070269793902404240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G021082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082P08LogPositive.lo = N3.frac (158125927667) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G021082P08LogPositive.hi = N3.frac (158125927691) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G021082P08LogValue.lo = N3.frac (158125927667) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G021082P08LogValue.hi = N3.frac (158125927691) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (158125927667 : Int) * 549755813888 = (158125927667 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G021082P08LogPositive.lo = q11EdgeS002G021082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (158125927691 : Int) * 549755813888 = (158125927691 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G021082P08LogPositive.hi = q11EdgeS002G021082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G021082P08AtanMagnitude : Rat := ((5739398077235771187671 : Rat) / 893182176650000000000)
def q11EdgeS002G021082P08AtanReduced : Rat := ((893182176650000000000 : Rat) / 5739398077235771187671)
def q11EdgeS002G021082P08AtanRatio : Rat := ((-2166669370635771187671 : Rat) / 23850774485593084750684)
def q11EdgeS002G021082P08AtanDown : Rat := ((-99882633497 : Rat) / 1099511627776)
def q11EdgeS002G021082P08AtanUp : Rat := ((-12485329187 : Rat) / 137438953472)
def q11EdgeS002G021082P08AtanIndex : Nat := 1
theorem q11EdgeS002G021082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G021082P08AtanArgument = q11EdgeS002G021082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G021082P08AtanArgument = N3.frac (5739398077235771187671) (893182176650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (0 : Int) * 893182176650000000000 ≤ (5739398077235771187671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5739398077235771187671 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G021082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G021082P08AtanMagnitude = N3.frac (5739398077235771187671) (893182176650000000000) := rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5739398077235771187671 : Int) * 893182176650000000000 = (5739398077235771187671 : Int) * 893182176650000000000 := rfl
  have hBridge11 : q11EdgeS002G021082P08AtanArgument = q11EdgeS002G021082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G021082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G021082P08AtanMagnitude = q11EdgeS002G021082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G021082P08AtanMagnitude = N3.frac (5739398077235771187671) (893182176650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (1 : Int) * 893182176650000000000 < (5739398077235771187671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4846215900585771187670 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G021082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5739398077235771187671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5739398077235771187671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 893182176650000000000 * (5739398077235771187671 : Int) = (893182176650000000000 : Int) * 1 * (5739398077235771187671 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G021082P08AtanMagnitude) = N3.frac (893182176650000000000) (5739398077235771187671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G021082P08AtanReduced = N3.frac (893182176650000000000) (5739398077235771187671) := rfl
  have hInt14 : (5739398077235771187671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5739398077235771187671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (893182176650000000000 : Int) * 5739398077235771187671 = (893182176650000000000 : Int) * 5739398077235771187671 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G021082P08AtanMagnitude) = q11EdgeS002G021082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G021082P08AtanIndex_exact : atIdx q11EdgeS002G021082P08AtanReduced = q11EdgeS002G021082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G021082P08AtanReduced = N3.frac (893182176650000000000) (5739398077235771187671) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5739398077235771187671 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5739398077235771187670 rfl
  have hInt12 : (1 : Int) * 5739398077235771187671 ≤ (893182176650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1406059335964228812329 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G021082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5739398077235771187671 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5739398077235771187670 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (893182176650000000000 : Int) * 8 < (3 : Int) * 5739398077235771187671 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10072736818507313563012 rfl
  have hBridge25 : q11EdgeS002G021082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G021082P08AtanIndex]
theorem q11EdgeS002G021082P08AtanRatio_exact : (q11EdgeS002G021082P08AtanReduced - (q11EdgeS002G021082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G021082P08AtanReduced * ((q11EdgeS002G021082P08AtanIndex : Rat) / 4)) = q11EdgeS002G021082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G021082P08AtanReduced = N3.frac (893182176650000000000) (5739398077235771187671) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G021082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G021082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G021082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G021082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5739398077235771187671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22957592308943084750684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((893182176650000000000 : Int) * 4 - (1 : Int) * 5739398077235771187671) * (22957592308943084750684 : Int) = (-2166669370635771187671 : Int) * 5739398077235771187671 * 4 := rfl
  have hBridge16 : (q11EdgeS002G021082P08AtanReduced - ((q11EdgeS002G021082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2166669370635771187671) (22957592308943084750684) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5739398077235771187671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5739398077235771187671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (893182176650000000000 : Int) * (1 : Int) * (5739398077235771187671 : Int) = (223295544162500000000 : Int) * 5739398077235771187671 * 4 := rfl
  have hBridge22 : (q11EdgeS002G021082P08AtanReduced * ((q11EdgeS002G021082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (223295544162500000000) (5739398077235771187671) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5739398077235771187671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5739398077235771187671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5739398077235771187671 + (223295544162500000000 : Int) * 1) * (5739398077235771187671 : Int) = (5962693621398271187671 : Int) * 1 * 5739398077235771187671 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G021082P08AtanReduced * ((q11EdgeS002G021082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5962693621398271187671) (5739398077235771187671) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22957592308943084750684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5739398077235771187671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23850774485593084750684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5962693621398271187671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2166669370635771187671 : Int) * 5739398077235771187671 * (23850774485593084750684 : Int) = (-2166669370635771187671 : Int) * 22957592308943084750684 * (5962693621398271187671 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082P08AtanReduced - ((q11EdgeS002G021082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082P08AtanReduced * ((q11EdgeS002G021082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2166669370635771187671) (23850774485593084750684) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G021082P08AtanRatio = N3.frac (-2166669370635771187671) (23850774485593084750684) := rfl
  have hInt35 : (23850774485593084750684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23850774485593084750684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2166669370635771187671 : Int) * 23850774485593084750684 = (-2166669370635771187671 : Int) * 23850774485593084750684 := rfl
  have hBridge38 : ((q11EdgeS002G021082P08AtanReduced - ((q11EdgeS002G021082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082P08AtanReduced * ((q11EdgeS002G021082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G021082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G021082P08AtanDown_exact : rdn q11EdgeS002G021082P08AtanRatio = q11EdgeS002G021082P08AtanDown := by
  have hBridge1 : q11EdgeS002G021082P08AtanRatio = N3.frac (-2166669370635771187671) (23850774485593084750684) := rfl
  have hInt2 : 0 < (23850774485593084750684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-99882633497 : Int) * 23850774485593084750684 ≤ (-2166669370635771187671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3954556261007599712252 rfl
  have hInt4 : (-2166669370635771187671 : Int) * 1099511627776 < ((-99882633497 : Int)+1) * 23850774485593084750684 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19896218224585485038431 rfl
  have hBridge5 : (rdn q11EdgeS002G021082P08AtanRatio) = N3.frac (-99882633497) 1099511627776 := root129_rdn_cert (-99882633497 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082P08AtanDown = N3.frac (-99882633497) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-99882633497 : Int) * 1099511627776 = (-99882633497 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G021082P08AtanRatio) = q11EdgeS002G021082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G021082P08AtanUp_exact : rup q11EdgeS002G021082P08AtanRatio = q11EdgeS002G021082P08AtanUp := by
  have hBridge1 : q11EdgeS002G021082P08AtanRatio = N3.frac (-2166669370635771187671) (23850774485593084750684) := rfl
  have hInt2 : 0 < (23850774485593084750684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-99882633496 : Int)-1) * 23850774485593084750684 < (-2166669370635771187671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3954556261007599712251 rfl
  have hInt4 : (-2166669370635771187671 : Int) * 1099511627776 ≤ (-99882633496 : Int) * 23850774485593084750684 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19896218224585485038432 rfl
  have hBridge5 : (rup q11EdgeS002G021082P08AtanRatio) = N3.frac (-99882633496) 1099511627776 := root129_rup_cert (-99882633496 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082P08AtanUp = N3.frac (-12485329187) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-99882633496 : Int) * 137438953472 = (-12485329187 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G021082P08AtanRatio) = q11EdgeS002G021082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G021082P08AtanH0 : Rat := ((8923004208384457516124161374156406301253523680884265035194255441767685019175889713206996131447020793581210220149761331585973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G021082P08AtanH1 : Rat := ((2454921047008426688156509745147049610678871747161521557602460315924593334883916447005730126367152763 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G021082P08AtanH2 : Rat := ((1217253567157143350923798199339689718032265007440838033463861519374720150613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G021082P08AtanH3 : Rat := ((143766243473953883639848584918960308804965131697759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G021082P08AtanH4 : Rat := ((13208395151492256683726855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G021082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082P08AtanP1 : Rat := ((9976540474296026449009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G021082P08AtanP2 : Rat := ((99531359835266784375913203039044878077082081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G021082P08AtanP3 : Rat := ((992978639858260961931199934214978696125652355352794354622654107729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G021082P08AtanP4 : Rat := ((9906491590657358050659817010716414026437392258263245160720322429285090903203883211290561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G021082P08AtanP5 : Rat := ((98832514312466356386037224516620300230022063234934027369782627612561552817905559101990589678843810428949504049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G021082P08AtanP6 : Rat := ((986006579214761925507159323402426780897791807755363592047621320399450289904487550213731792151794989394760127381096062003797137537441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G021082P08AtanH6_exact : hsum (-q11EdgeS002G021082P08AtanDown ^ 2) 6 0 = q11EdgeS002G021082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G021082P08AtanDown = N3.frac (-99882633497) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99882633497 : Int) * (-99882633497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9976540474296026449009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P08AtanDown ^ 2) = (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) := pow_two q11EdgeS002G021082P08AtanDown
  have hBridge8 : (q11EdgeS002G021082P08AtanDown ^ 2) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P08AtanDown ^ 2)) = N3.frac (-9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G021082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G021082P08AtanH5_exact : hsum (-q11EdgeS002G021082P08AtanDown ^ 2) 5 1 = q11EdgeS002G021082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G021082P08AtanDown = N3.frac (-99882633497) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99882633497 : Int) * (-99882633497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9976540474296026449009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P08AtanDown ^ 2) = (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) := pow_two q11EdgeS002G021082P08AtanDown
  have hBridge8 : (q11EdgeS002G021082P08AtanDown ^ 2) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P08AtanDown ^ 2)) = N3.frac (-9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9976540474296026449009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P08AtanDown ^ 2)) * q11EdgeS002G021082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082P08AtanDown ^ 2)) * q11EdgeS002G021082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082P08AtanDown ^ 2)) * q11EdgeS002G021082P08AtanH6)) = q11EdgeS002G021082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P08AtanDown ^ 2) 5 0 q11EdgeS002G021082P08AtanH6 q11EdgeS002G021082P08AtanH5 q11EdgeS002G021082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_11fd9ebf0cb2cf6a : q11EdgeS002G021082P08AtanH4 = N3.frac (13208395151492256683726855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G021082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P08AtanH4_exact : hsum (-q11EdgeS002G021082P08AtanDown ^ 2) 4 2 = q11EdgeS002G021082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G021082P08AtanDown = N3.frac (-99882633497) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99882633497 : Int) * (-99882633497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9976540474296026449009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P08AtanDown ^ 2) = (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) := pow_two q11EdgeS002G021082P08AtanDown
  have hBridge8 : (q11EdgeS002G021082P08AtanDown ^ 2) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P08AtanDown ^ 2)) = N3.frac (-9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P08AtanH4 = N3.frac (13208395151492256683726855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_11fd9ebf0cb2cf6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9976540474296026449009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9976540474296026449009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P08AtanDown ^ 2)) * q11EdgeS002G021082P08AtanH5) = N3.frac (-9976540474296026449009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9976540474296026449009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13208395151492256683726855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082P08AtanDown ^ 2)) * q11EdgeS002G021082P08AtanH5)) = N3.frac (13208395151492256683726855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13208395151492256683726855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13208395151492256683726855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082P08AtanDown ^ 2)) * q11EdgeS002G021082P08AtanH5)) = q11EdgeS002G021082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P08AtanDown ^ 2) 4 1 q11EdgeS002G021082P08AtanH5 q11EdgeS002G021082P08AtanH4 q11EdgeS002G021082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fbc3d51c9dc98a90 : q11EdgeS002G021082P08AtanH3 = N3.frac (143766243473953883639848584918960308804965131697759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G021082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P08AtanH3_exact : hsum (-q11EdgeS002G021082P08AtanDown ^ 2) 3 3 = q11EdgeS002G021082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G021082P08AtanDown = N3.frac (-99882633497) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99882633497 : Int) * (-99882633497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9976540474296026449009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P08AtanDown ^ 2) = (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) := pow_two q11EdgeS002G021082P08AtanDown
  have hBridge8 : (q11EdgeS002G021082P08AtanDown ^ 2) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P08AtanDown ^ 2)) = N3.frac (-9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P08AtanH3 = N3.frac (143766243473953883639848584918960308804965131697759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fbc3d51c9dc98a90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P08AtanH4 = N3.frac (13208395151492256683726855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_11fd9ebf0cb2cf6a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9976540474296026449009 : Int) * (13208395151492256683726855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-131774088829357894616601931421672877281741436695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P08AtanDown ^ 2)) * q11EdgeS002G021082P08AtanH4) = N3.frac (-131774088829357894616601931421672877281741436695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-131774088829357894616601931421672877281741436695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143766243473953883639848584918960308804965131697759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082P08AtanDown ^ 2)) * q11EdgeS002G021082P08AtanH4)) = N3.frac (143766243473953883639848584918960308804965131697759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143766243473953883639848584918960308804965131697759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143766243473953883639848584918960308804965131697759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082P08AtanDown ^ 2)) * q11EdgeS002G021082P08AtanH4)) = q11EdgeS002G021082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P08AtanDown ^ 2) 3 2 q11EdgeS002G021082P08AtanH4 q11EdgeS002G021082P08AtanH3 q11EdgeS002G021082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_80cf64c991149bf8 : q11EdgeS002G021082P08AtanH2 = N3.frac (1217253567157143350923798199339689718032265007440838033463861519374720150613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G021082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P08AtanH2_exact : hsum (-q11EdgeS002G021082P08AtanDown ^ 2) 2 4 = q11EdgeS002G021082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G021082P08AtanDown = N3.frac (-99882633497) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99882633497 : Int) * (-99882633497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9976540474296026449009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P08AtanDown ^ 2) = (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) := pow_two q11EdgeS002G021082P08AtanDown
  have hBridge8 : (q11EdgeS002G021082P08AtanDown ^ 2) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P08AtanDown ^ 2)) = N3.frac (-9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P08AtanH2 = N3.frac (1217253567157143350923798199339689718032265007440838033463861519374720150613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_80cf64c991149bf8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P08AtanH3 = N3.frac (143766243473953883639848584918960308804965131697759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fbc3d51c9dc98a90
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9976540474296026449009 : Int) * (143766243473953883639848584918960308804965131697759 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1434289746855397895485393735030562687236266618793180902882315624213070831 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P08AtanDown ^ 2)) * q11EdgeS002G021082P08AtanH3) = N3.frac (-1434289746855397895485393735030562687236266618793180902882315624213070831) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1434289746855397895485393735030562687236266618793180902882315624213070831 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217253567157143350923798199339689718032265007440838033463861519374720150613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082P08AtanDown ^ 2)) * q11EdgeS002G021082P08AtanH3)) = N3.frac (1217253567157143350923798199339689718032265007440838033463861519374720150613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217253567157143350923798199339689718032265007440838033463861519374720150613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217253567157143350923798199339689718032265007440838033463861519374720150613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082P08AtanDown ^ 2)) * q11EdgeS002G021082P08AtanH3)) = q11EdgeS002G021082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P08AtanDown ^ 2) 2 3 q11EdgeS002G021082P08AtanH3 q11EdgeS002G021082P08AtanH2 q11EdgeS002G021082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d7d00f79eb468567 : q11EdgeS002G021082P08AtanH1 = N3.frac (2454921047008426688156509745147049610678871747161521557602460315924593334883916447005730126367152763) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G021082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P08AtanH1_exact : hsum (-q11EdgeS002G021082P08AtanDown ^ 2) 1 5 = q11EdgeS002G021082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G021082P08AtanDown = N3.frac (-99882633497) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99882633497 : Int) * (-99882633497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9976540474296026449009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P08AtanDown ^ 2) = (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) := pow_two q11EdgeS002G021082P08AtanDown
  have hBridge8 : (q11EdgeS002G021082P08AtanDown ^ 2) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P08AtanDown ^ 2)) = N3.frac (-9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P08AtanH1 = N3.frac (2454921047008426688156509745147049610678871747161521557602460315924593334883916447005730126367152763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d7d00f79eb468567
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P08AtanH2 = N3.frac (1217253567157143350923798199339689718032265007440838033463861519374720150613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_80cf64c991149bf8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9976540474296026449009 : Int) * (1217253567157143350923798199339689718032265007440838033463861519374720150613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12143979480224457009740325478783081687251976160412391686372741110070448392723388270791084044592517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P08AtanDown ^ 2)) * q11EdgeS002G021082P08AtanH2) = N3.frac (-12143979480224457009740325478783081687251976160412391686372741110070448392723388270791084044592517) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12143979480224457009740325478783081687251976160412391686372741110070448392723388270791084044592517 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2454921047008426688156509745147049610678871747161521557602460315924593334883916447005730126367152763 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082P08AtanDown ^ 2)) * q11EdgeS002G021082P08AtanH2)) = N3.frac (2454921047008426688156509745147049610678871747161521557602460315924593334883916447005730126367152763) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2454921047008426688156509745147049610678871747161521557602460315924593334883916447005730126367152763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2454921047008426688156509745147049610678871747161521557602460315924593334883916447005730126367152763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082P08AtanDown ^ 2)) * q11EdgeS002G021082P08AtanH2)) = q11EdgeS002G021082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P08AtanDown ^ 2) 1 4 q11EdgeS002G021082P08AtanH2 q11EdgeS002G021082P08AtanH1 q11EdgeS002G021082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1a02bfcc51074da7 : q11EdgeS002G021082P08AtanH0 = N3.frac (8923004208384457516124161374156406301253523680884265035194255441767685019175889713206996131447020793581210220149761331585973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G021082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P08AtanH0_exact : hsum (-q11EdgeS002G021082P08AtanDown ^ 2) 0 6 = q11EdgeS002G021082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G021082P08AtanDown = N3.frac (-99882633497) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99882633497 : Int) * (-99882633497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9976540474296026449009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P08AtanDown ^ 2) = (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) := pow_two q11EdgeS002G021082P08AtanDown
  have hBridge8 : (q11EdgeS002G021082P08AtanDown ^ 2) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P08AtanDown ^ 2)) = N3.frac (-9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P08AtanH0 = N3.frac (8923004208384457516124161374156406301253523680884265035194255441767685019175889713206996131447020793581210220149761331585973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a02bfcc51074da7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P08AtanH1 = N3.frac (2454921047008426688156509745147049610678871747161521557602460315924593334883916447005730126367152763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d7d00f79eb468567
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9976540474296026449009 : Int) * (2454921047008426688156509745147049610678871747161521557602460315924593334883916447005730126367152763 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-24491619186680747033598556834029843298906891268994436763979228645658991112465026184725017668656792344194270735808732961867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P08AtanDown ^ 2)) * q11EdgeS002G021082P08AtanH1) = N3.frac (-24491619186680747033598556834029843298906891268994436763979228645658991112465026184725017668656792344194270735808732961867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-24491619186680747033598556834029843298906891268994436763979228645658991112465026184725017668656792344194270735808732961867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8923004208384457516124161374156406301253523680884265035194255441767685019175889713206996131447020793581210220149761331585973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082P08AtanDown ^ 2)) * q11EdgeS002G021082P08AtanH1)) = N3.frac (8923004208384457516124161374156406301253523680884265035194255441767685019175889713206996131447020793581210220149761331585973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8923004208384457516124161374156406301253523680884265035194255441767685019175889713206996131447020793581210220149761331585973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8923004208384457516124161374156406301253523680884265035194255441767685019175889713206996131447020793581210220149761331585973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082P08AtanDown ^ 2)) * q11EdgeS002G021082P08AtanH1)) = q11EdgeS002G021082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P08AtanDown ^ 2) 0 5 q11EdgeS002G021082P08AtanH1 q11EdgeS002G021082P08AtanH0 q11EdgeS002G021082P08AtanH1_exact hBridge33
theorem q11EdgeS002G021082P08AtanP0_exact : (q11EdgeS002G021082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G021082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G021082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_62842405919b744a : q11EdgeS002G021082P08AtanP1 = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G021082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P08AtanP1_exact : (q11EdgeS002G021082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G021082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G021082P08AtanP1 = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62842405919b744a
  have hBridge2 : q11EdgeS002G021082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082P08AtanDown = N3.frac (-99882633497) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99882633497 : Int) * (-99882633497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9976540474296026449009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P08AtanDown ^ 2) = (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) := pow_two q11EdgeS002G021082P08AtanDown
  have hBridge10 : (q11EdgeS002G021082P08AtanDown ^ 2) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9976540474296026449009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9976540474296026449009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P08AtanP0 * (q11EdgeS002G021082P08AtanDown ^ 2)) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9976540474296026449009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9976540474296026449009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P08AtanP0 * (q11EdgeS002G021082P08AtanDown ^ 2)) = q11EdgeS002G021082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P08AtanDown ^ 2) 0 q11EdgeS002G021082P08AtanP0 q11EdgeS002G021082P08AtanP1 q11EdgeS002G021082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f23dbdced04a5262 : q11EdgeS002G021082P08AtanP2 = N3.frac (99531359835266784375913203039044878077082081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G021082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P08AtanP2_exact : (q11EdgeS002G021082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G021082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G021082P08AtanP2 = N3.frac (99531359835266784375913203039044878077082081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f23dbdced04a5262
  have hBridge2 : q11EdgeS002G021082P08AtanP1 = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62842405919b744a
  have hBridge3 : q11EdgeS002G021082P08AtanDown = N3.frac (-99882633497) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99882633497 : Int) * (-99882633497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9976540474296026449009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P08AtanDown ^ 2) = (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) := pow_two q11EdgeS002G021082P08AtanDown
  have hBridge10 : (q11EdgeS002G021082P08AtanDown ^ 2) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9976540474296026449009 : Int) * (9976540474296026449009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (99531359835266784375913203039044878077082081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P08AtanP1 * (q11EdgeS002G021082P08AtanDown ^ 2)) = N3.frac (99531359835266784375913203039044878077082081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99531359835266784375913203039044878077082081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (99531359835266784375913203039044878077082081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P08AtanP1 * (q11EdgeS002G021082P08AtanDown ^ 2)) = q11EdgeS002G021082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P08AtanDown ^ 2) 1 q11EdgeS002G021082P08AtanP1 q11EdgeS002G021082P08AtanP2 q11EdgeS002G021082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_af2f5a1c7e2aa9fb : q11EdgeS002G021082P08AtanP3 = N3.frac (992978639858260961931199934214978696125652355352794354622654107729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G021082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P08AtanP3_exact : (q11EdgeS002G021082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G021082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G021082P08AtanP3 = N3.frac (992978639858260961931199934214978696125652355352794354622654107729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af2f5a1c7e2aa9fb
  have hBridge2 : q11EdgeS002G021082P08AtanP2 = N3.frac (99531359835266784375913203039044878077082081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f23dbdced04a5262
  have hBridge3 : q11EdgeS002G021082P08AtanDown = N3.frac (-99882633497) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99882633497 : Int) * (-99882633497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9976540474296026449009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P08AtanDown ^ 2) = (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) := pow_two q11EdgeS002G021082P08AtanDown
  have hBridge10 : (q11EdgeS002G021082P08AtanDown ^ 2) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99531359835266784375913203039044878077082081 : Int) * (9976540474296026449009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (992978639858260961931199934214978696125652355352794354622654107729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P08AtanP2 * (q11EdgeS002G021082P08AtanDown ^ 2)) = N3.frac (992978639858260961931199934214978696125652355352794354622654107729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (992978639858260961931199934214978696125652355352794354622654107729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (992978639858260961931199934214978696125652355352794354622654107729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P08AtanP2 * (q11EdgeS002G021082P08AtanDown ^ 2)) = q11EdgeS002G021082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P08AtanDown ^ 2) 2 q11EdgeS002G021082P08AtanP2 q11EdgeS002G021082P08AtanP3 q11EdgeS002G021082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9ef7945d615a3d5c : q11EdgeS002G021082P08AtanP4 = N3.frac (9906491590657358050659817010716414026437392258263245160720322429285090903203883211290561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G021082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P08AtanP4_exact : (q11EdgeS002G021082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G021082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G021082P08AtanP4 = N3.frac (9906491590657358050659817010716414026437392258263245160720322429285090903203883211290561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ef7945d615a3d5c
  have hBridge2 : q11EdgeS002G021082P08AtanP3 = N3.frac (992978639858260961931199934214978696125652355352794354622654107729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af2f5a1c7e2aa9fb
  have hBridge3 : q11EdgeS002G021082P08AtanDown = N3.frac (-99882633497) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99882633497 : Int) * (-99882633497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9976540474296026449009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P08AtanDown ^ 2) = (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) := pow_two q11EdgeS002G021082P08AtanDown
  have hBridge10 : (q11EdgeS002G021082P08AtanDown ^ 2) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (992978639858260961931199934214978696125652355352794354622654107729 : Int) * (9976540474296026449009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9906491590657358050659817010716414026437392258263245160720322429285090903203883211290561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P08AtanP3 * (q11EdgeS002G021082P08AtanDown ^ 2)) = N3.frac (9906491590657358050659817010716414026437392258263245160720322429285090903203883211290561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9906491590657358050659817010716414026437392258263245160720322429285090903203883211290561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9906491590657358050659817010716414026437392258263245160720322429285090903203883211290561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P08AtanP3 * (q11EdgeS002G021082P08AtanDown ^ 2)) = q11EdgeS002G021082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P08AtanDown ^ 2) 3 q11EdgeS002G021082P08AtanP3 q11EdgeS002G021082P08AtanP4 q11EdgeS002G021082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_66ca6bcb390a0080 : q11EdgeS002G021082P08AtanP5 = N3.frac (98832514312466356386037224516620300230022063234934027369782627612561552817905559101990589678843810428949504049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G021082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P08AtanP5_exact : (q11EdgeS002G021082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G021082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G021082P08AtanP5 = N3.frac (98832514312466356386037224516620300230022063234934027369782627612561552817905559101990589678843810428949504049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_66ca6bcb390a0080
  have hBridge2 : q11EdgeS002G021082P08AtanP4 = N3.frac (9906491590657358050659817010716414026437392258263245160720322429285090903203883211290561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ef7945d615a3d5c
  have hBridge3 : q11EdgeS002G021082P08AtanDown = N3.frac (-99882633497) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99882633497 : Int) * (-99882633497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9976540474296026449009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P08AtanDown ^ 2) = (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) := pow_two q11EdgeS002G021082P08AtanDown
  have hBridge10 : (q11EdgeS002G021082P08AtanDown ^ 2) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9906491590657358050659817010716414026437392258263245160720322429285090903203883211290561 : Int) * (9976540474296026449009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (98832514312466356386037224516620300230022063234934027369782627612561552817905559101990589678843810428949504049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P08AtanP4 * (q11EdgeS002G021082P08AtanDown ^ 2)) = N3.frac (98832514312466356386037224516620300230022063234934027369782627612561552817905559101990589678843810428949504049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98832514312466356386037224516620300230022063234934027369782627612561552817905559101990589678843810428949504049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (98832514312466356386037224516620300230022063234934027369782627612561552817905559101990589678843810428949504049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P08AtanP4 * (q11EdgeS002G021082P08AtanDown ^ 2)) = q11EdgeS002G021082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P08AtanDown ^ 2) 4 q11EdgeS002G021082P08AtanP4 q11EdgeS002G021082P08AtanP5 q11EdgeS002G021082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f7a971a703f387f9 : q11EdgeS002G021082P08AtanP6 = N3.frac (986006579214761925507159323402426780897791807755363592047621320399450289904487550213731792151794989394760127381096062003797137537441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G021082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P08AtanP6_exact : (q11EdgeS002G021082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G021082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G021082P08AtanP6 = N3.frac (986006579214761925507159323402426780897791807755363592047621320399450289904487550213731792151794989394760127381096062003797137537441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f7a971a703f387f9
  have hBridge2 : q11EdgeS002G021082P08AtanP5 = N3.frac (98832514312466356386037224516620300230022063234934027369782627612561552817905559101990589678843810428949504049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_66ca6bcb390a0080
  have hBridge3 : q11EdgeS002G021082P08AtanDown = N3.frac (-99882633497) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99882633497 : Int) * (-99882633497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9976540474296026449009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P08AtanDown ^ 2) = (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanDown) := pow_two q11EdgeS002G021082P08AtanDown
  have hBridge10 : (q11EdgeS002G021082P08AtanDown ^ 2) = N3.frac (9976540474296026449009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98832514312466356386037224516620300230022063234934027369782627612561552817905559101990589678843810428949504049 : Int) * (9976540474296026449009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (986006579214761925507159323402426780897791807755363592047621320399450289904487550213731792151794989394760127381096062003797137537441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P08AtanP5 * (q11EdgeS002G021082P08AtanDown ^ 2)) = N3.frac (986006579214761925507159323402426780897791807755363592047621320399450289904487550213731792151794989394760127381096062003797137537441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (986006579214761925507159323402426780897791807755363592047621320399450289904487550213731792151794989394760127381096062003797137537441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (986006579214761925507159323402426780897791807755363592047621320399450289904487550213731792151794989394760127381096062003797137537441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P08AtanP5 * (q11EdgeS002G021082P08AtanDown ^ 2)) = q11EdgeS002G021082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P08AtanDown ^ 2) 5 q11EdgeS002G021082P08AtanP5 q11EdgeS002G021082P08AtanP6 q11EdgeS002G021082P08AtanP5_exact hBridge19
def q11EdgeS002G021082P08AtanSeries : QI := ⟨((-14006966425068164195289091848520903806266883323346111776892221365529797876554657705301883196326167312964743844779027140967728543577527386476530981182904670181633 : Rat) / (45045 * 2 ^ 520)), ((-14006966424926862531249031020827558995689745638855532407353805818256516894318408251911325527687090893484926616729112099909712617336019514881664280222091279247103 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G021082P08AtanShifted : QI := ⟨((2276399033377282289927529669988117895241851866617143371396167182648543231116978988954196775718091696234987671297955672833589066153050095163688689414271671035580324335493128399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2276399033390757866743066706721166155471772960174997139459742666005804523994407335579483875683685400110307908177639192338800728310884827872157017977033037608443654900409098033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G021082P08AtanPositive : QI := ⟨((20884973945069739063229901921144232301457659853756929418428039660666812630190294317029122072016201951376368917820213902071428487148847267534946754001581906535041264831736914127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20884973945083214640119163897843621416954953012261582788397414464506078849788860093492354345411319937914047605354307597956070994649944971942720178224897976872948187159284604721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G021082P08AtanValue : QI := ⟨((389340291577 : Rat) / 274877906944), ((778680583155 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_fb07eea6f8b1f42d : q11EdgeS002G021082P08AtanSeries.lo = N3.frac (-14006966425068164195289091848520903806266883323346111776892221365529797876554657705301883196326167312964743844779027140967728543577527386476530981182904670181633) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e32d73bc15c2a709 : q11EdgeS002G021082P08AtanSeries.hi = N3.frac (-14006966424926862531249031020827558995689745638855532407353805818256516894318408251911325527687090893484926616729112099909712617336019514881664280222091279247103) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P08AtanSeries_exact : atser q11EdgeS002G021082P08AtanRatio = q11EdgeS002G021082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G021082P08AtanRatio q11EdgeS002G021082P08AtanDown q11EdgeS002G021082P08AtanUp q11EdgeS002G021082P08AtanH0 q11EdgeS002G021082P08AtanP6 q11EdgeS002G021082P08AtanSeries
    q11EdgeS002G021082P08AtanDown_exact q11EdgeS002G021082P08AtanUp_exact q11EdgeS002G021082P08AtanH0_exact q11EdgeS002G021082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P08AtanDown = N3.frac (-99882633497) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G021082P08AtanUp = N3.frac (-12485329187) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G021082P08AtanH0 = N3.frac (8923004208384457516124161374156406301253523680884265035194255441767685019175889713206996131447020793581210220149761331585973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a02bfcc51074da7
  have hBridge7 : q11EdgeS002G021082P08AtanP6 = N3.frac (986006579214761925507159323402426780897791807755363592047621320399450289904487550213731792151794989394760127381096062003797137537441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f7a971a703f387f9
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-99882633497 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99882633496 rfl
  have hBridge11 : q11EdgeS002G021082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-99882633497 : Int) * (8923004208384457516124161374156406301253523680884265035194255441767685019175889713206996131447020793581210220149761331585973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-891253159038253384554196578481348218142727077497573429384519622489879508588482809203146835093619614197810110524929295534824430905137581 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanH0) = N3.frac (-891253159038253384554196578481348218142727077497573429384519622489879508588482809203146835093619614197810110524929295534824430905137581) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G021082P08AtanDown) = N3.frac (99882633497) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-99882633497) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (99882633497 : Int) * (986006579214761925507159323402426780897791807755363592047621320399450289904487550213731792151794989394760127381096062003797137537441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (98484933777338763457541610548991089196791659750638063900469984116101502946800329113597556612154719916397827655435052407275256910989920518261177 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G021082P08AtanDown) * q11EdgeS002G021082P08AtanP6) = N3.frac (98484933777338763457541610548991089196791659750638063900469984116101502946800329113597556612154719916397827655435052407275256910989920518261177) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (98484933777338763457541610548991089196791659750638063900469984116101502946800329113597556612154719916397827655435052407275256910989920518261177 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (98484933777338763457541610548991089196791659750638063900469984116101502946800329113597556612154719916397827655435052407275256910989920518261177 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G021082P08AtanDown) * q11EdgeS002G021082P08AtanP6) / (13 : Rat)) = N3.frac (98484933777338763457541610548991089196791659750638063900469984116101502946800329113597556612154719916397827655435052407275256910989920518261177) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-891253159038253384554196578481348218142727077497573429384519622489879508588482809203146835093619614197810110524929295534824430905137581 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (98484933777338763457541610548991089196791659750638063900469984116101502946800329113597556612154719916397827655435052407275256910989920518261177 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14006966425068164195289091848520903806266883323346111776892221365529797876554657705301883196326167312964743844779027140967728543577527386476530981182904670181633 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanH0) - (((-q11EdgeS002G021082P08AtanDown) * q11EdgeS002G021082P08AtanP6) / (13 : Rat))) = N3.frac (-14006966425068164195289091848520903806266883323346111776892221365529797876554657705301883196326167312964743844779027140967728543577527386476530981182904670181633) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-891253159038253384554196578481348218142727077497573429384519622489879508588482809203146835093619614197810110524929295534824430905137581 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (98484933777338763457541610548991089196791659750638063900469984116101502946800329113597556612154719916397827655435052407275256910989920518261177 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14006966425067481694698014890890143042905778815097978010690149443746967619564733121886461870045410081897421612570006504022076378664344968946137821033713120225023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanH0) + (((-q11EdgeS002G021082P08AtanDown) * q11EdgeS002G021082P08AtanP6) / (13 : Rat))) = N3.frac (-14006966425067481694698014890890143042905778815097978010690149443746967619564733121886461870045410081897421612570006504022076378664344968946137821033713120225023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-12485329187 : Int) * 1099511627776 - (-99882633497 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G021082P08AtanUp - q11EdgeS002G021082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-14006966425067481694698014890890143042905778815097978010690149443746967619564733121886461870045410081897421612570006504022076378664344968946137821033713120225023 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14006966424926862531249031020827558995689745638855532407353805818256516894318408251911325527687090893484926616729112099909712617336019514881664280222091279247103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanH0) + (((-q11EdgeS002G021082P08AtanDown) * q11EdgeS002G021082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G021082P08AtanUp - q11EdgeS002G021082P08AtanDown)) = N3.frac (-14006966424926862531249031020827558995689745638855532407353805818256516894318408251911325527687090893484926616729112099909712617336019514881664280222091279247103) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G021082P08AtanSeries.lo = N3.frac (-14006966425068164195289091848520903806266883323346111776892221365529797876554657705301883196326167312964743844779027140967728543577527386476530981182904670181633) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb07eea6f8b1f42d
  have hBridge53 : q11EdgeS002G021082P08AtanSeries.hi = N3.frac (-14006966424926862531249031020827558995689745638855532407353805818256516894318408251911325527687090893484926616729112099909712617336019514881664280222091279247103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e32d73bc15c2a709
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-14006966425068164195289091848520903806266883323346111776892221365529797876554657705301883196326167312964743844779027140967728543577527386476530981182904670181633 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14006966425068164195289091848520903806266883323346111776892221365529797876554657705301883196326167312964743844779027140967728543577527386476530981182904670181633 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanH0) - (((-q11EdgeS002G021082P08AtanDown) * q11EdgeS002G021082P08AtanP6) / (13 : Rat))) = q11EdgeS002G021082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-14006966424926862531249031020827558995689745638855532407353805818256516894318408251911325527687090893484926616729112099909712617336019514881664280222091279247103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14006966424926862531249031020827558995689745638855532407353805818256516894318408251911325527687090893484926616729112099909712617336019514881664280222091279247103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G021082P08AtanDown * q11EdgeS002G021082P08AtanH0) + (((-q11EdgeS002G021082P08AtanDown) * q11EdgeS002G021082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G021082P08AtanUp - q11EdgeS002G021082P08AtanDown)) = q11EdgeS002G021082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ea27ee7c514cd218 : q11EdgeS002G021082P08AtanShifted.lo = N3.frac (2276399033377282289927529669988117895241851866617143371396167182648543231116978988954196775718091696234987671297955672833589066153050095163688689414271671035580324335493128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c0a12c3975ba0f1d : q11EdgeS002G021082P08AtanShifted.hi = N3.frac (2276399033390757866743066706721166155471772960174997139459742666005804523994407335579483875683685400110307908177639192338800728310884827872157017977033037608443654900409098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P08AtanShifted_exact : atanS q11EdgeS002G021082P08AtanReduced = q11EdgeS002G021082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G021082P08AtanReduced q11EdgeS002G021082P08AtanRatio q11EdgeS002G021082P08AtanIndex q11EdgeS002G021082P08AtanSeries q11EdgeS002G021082P08AtanShifted
    q11EdgeS002G021082P08AtanIndex_exact q11EdgeS002G021082P08AtanRatio_exact q11EdgeS002G021082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G021082P08AtanSeries.lo = N3.frac (-14006966425068164195289091848520903806266883323346111776892221365529797876554657705301883196326167312964743844779027140967728543577527386476530981182904670181633) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb07eea6f8b1f42d
  have hBridge9 : q11EdgeS002G021082P08AtanSeries.hi = N3.frac (-14006966424926862531249031020827558995689745638855532407353805818256516894318408251911325527687090893484926616729112099909712617336019514881664280222091279247103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e32d73bc15c2a709
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14006966425068164195289091848520903806266883323346111776892221365529797876554657705301883196326167312964743844779027140967728543577527386476530981182904670181633 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2276399033377282289927529669988117895241851866617143371396167182648543231116978988954196775718091696234987671297955672833589066153050095163688689414271671035580324335493128399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G021082P08AtanSeries.lo) = N3.frac (2276399033377282289927529669988117895241851866617143371396167182648543231116978988954196775718091696234987671297955672833589066153050095163688689414271671035580324335493128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14006966424926862531249031020827558995689745638855532407353805818256516894318408251911325527687090893484926616729112099909712617336019514881664280222091279247103 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2276399033390757866743066706721166155471772960174997139459742666005804523994407335579483875683685400110307908177639192338800728310884827872157017977033037608443654900409098033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G021082P08AtanSeries.hi) = N3.frac (2276399033390757866743066706721166155471772960174997139459742666005804523994407335579483875683685400110307908177639192338800728310884827872157017977033037608443654900409098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G021082P08AtanShifted.lo = N3.frac (2276399033377282289927529669988117895241851866617143371396167182648543231116978988954196775718091696234987671297955672833589066153050095163688689414271671035580324335493128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea27ee7c514cd218
  have hBridge21 : q11EdgeS002G021082P08AtanShifted.hi = N3.frac (2276399033390757866743066706721166155471772960174997139459742666005804523994407335579483875683685400110307908177639192338800728310884827872157017977033037608443654900409098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0a12c3975ba0f1d
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2276399033377282289927529669988117895241851866617143371396167182648543231116978988954196775718091696234987671297955672833589066153050095163688689414271671035580324335493128399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2276399033377282289927529669988117895241851866617143371396167182648543231116978988954196775718091696234987671297955672833589066153050095163688689414271671035580324335493128399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G021082P08AtanSeries.lo) = q11EdgeS002G021082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2276399033390757866743066706721166155471772960174997139459742666005804523994407335579483875683685400110307908177639192338800728310884827872157017977033037608443654900409098033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2276399033390757866743066706721166155471772960174997139459742666005804523994407335579483875683685400110307908177639192338800728310884827872157017977033037608443654900409098033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G021082P08AtanSeries.hi) = q11EdgeS002G021082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G021082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_840e6434ba7e2e17 : q11EdgeS002G021082P08AtanPositive.lo = N3.frac (20884973945069739063229901921144232301457659853756929418428039660666812630190294317029122072016201951376368917820213902071428487148847267534946754001581906535041264831736914127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_71095522439c5abf : q11EdgeS002G021082P08AtanPositive.hi = N3.frac (20884973945083214640119163897843621416954953012261582788397414464506078849788860093492354345411319937914047605354307597956070994649944971942720178224897976872948187159284604721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P08AtanPositive_exact : atanP q11EdgeS002G021082P08AtanMagnitude = q11EdgeS002G021082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G021082P08AtanMagnitude q11EdgeS002G021082P08AtanReduced q11EdgeS002G021082P08AtanShifted q11EdgeS002G021082P08AtanPositive
    q11EdgeS002G021082P08AtanReduced_exact q11EdgeS002G021082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P08AtanMagnitude = N3.frac (5739398077235771187671) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (1 : Int) * 893182176650000000000 < (5739398077235771187671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4846215900585771187670 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G021082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G021082P08AtanShifted.lo = N3.frac (2276399033377282289927529669988117895241851866617143371396167182648543231116978988954196775718091696234987671297955672833589066153050095163688689414271671035580324335493128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea27ee7c514cd218
  have hBridge24 : q11EdgeS002G021082P08AtanShifted.hi = N3.frac (2276399033390757866743066706721166155471772960174997139459742666005804523994407335579483875683685400110307908177639192338800728310884827872157017977033037608443654900409098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0a12c3975ba0f1d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2276399033390757866743066706721166155471772960174997139459742666005804523994407335579483875683685400110307908177639192338800728310884827872157017977033037608443654900409098033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20884973945069739063229901921144232301457659853756929418428039660666812630190294317029122072016201951376368917820213902071428487148847267534946754001581906535041264831736914127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082P08AtanShifted.hi) = N3.frac (20884973945069739063229901921144232301457659853756929418428039660666812630190294317029122072016201951376368917820213902071428487148847267534946754001581906535041264831736914127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2276399033377282289927529669988117895241851866617143371396167182648543231116978988954196775718091696234987671297955672833589066153050095163688689414271671035580324335493128399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20884973945083214640119163897843621416954953012261582788397414464506078849788860093492354345411319937914047605354307597956070994649944971942720178224897976872948187159284604721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082P08AtanShifted.lo) = N3.frac (20884973945083214640119163897843621416954953012261582788397414464506078849788860093492354345411319937914047605354307597956070994649944971942720178224897976872948187159284604721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G021082P08AtanPositive.lo = N3.frac (20884973945069739063229901921144232301457659853756929418428039660666812630190294317029122072016201951376368917820213902071428487148847267534946754001581906535041264831736914127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_840e6434ba7e2e17
  have hBridge46 : q11EdgeS002G021082P08AtanPositive.hi = N3.frac (20884973945083214640119163897843621416954953012261582788397414464506078849788860093492354345411319937914047605354307597956070994649944971942720178224897976872948187159284604721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71095522439c5abf
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20884973945069739063229901921144232301457659853756929418428039660666812630190294317029122072016201951376368917820213902071428487148847267534946754001581906535041264831736914127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20884973945069739063229901921144232301457659853756929418428039660666812630190294317029122072016201951376368917820213902071428487148847267534946754001581906535041264831736914127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082P08AtanShifted.hi) = q11EdgeS002G021082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20884973945083214640119163897843621416954953012261582788397414464506078849788860093492354345411319937914047605354307597956070994649944971942720178224897976872948187159284604721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20884973945083214640119163897843621416954953012261582788397414464506078849788860093492354345411319937914047605354307597956070994649944971942720178224897976872948187159284604721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082P08AtanShifted.lo) = q11EdgeS002G021082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G021082P08AtanValue_exact : atanI q11EdgeS002G021082P08AtanArgument = q11EdgeS002G021082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G021082P08AtanArgument q11EdgeS002G021082P08AtanMagnitude q11EdgeS002G021082P08AtanPositive q11EdgeS002G021082P08AtanValue
    q11EdgeS002G021082P08AtanMagnitude_exact q11EdgeS002G021082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P08AtanArgument = N3.frac (5739398077235771187671) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (0 : Int) * 893182176650000000000 ≤ (5739398077235771187671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5739398077235771187671 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G021082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082P08AtanPositive.lo = N3.frac (20884973945069739063229901921144232301457659853756929418428039660666812630190294317029122072016201951376368917820213902071428487148847267534946754001581906535041264831736914127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_840e6434ba7e2e17
  have hBridge10 : q11EdgeS002G021082P08AtanPositive.hi = N3.frac (20884973945083214640119163897843621416954953012261582788397414464506078849788860093492354345411319937914047605354307597956070994649944971942720178224897976872948187159284604721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71095522439c5abf
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1557361166308 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20884973945069739063229901921144232301457659853756929418428039660666812630190294317029122072016201951376368917820213902071428487148847267534946754001581906535041264831736914127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9401882798526000688894051056444464378194492968822496665290891329472607421688189576324479784096183449916517987104903916809531176613690875055074584770829942472957197164899991552 rfl
  have hInt13 : (20884973945069739063229901921144232301457659853756929418428039660666812630190294317029122072016201951376368917820213902071428487148847267534946754001581906535041264831736914127 : Int) * 1099511627776 < ((1557361166308 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5343105194742170364580361932915456002965371127578488678936594638116427264216666956147210346785851825969651081547690423051487955497249877953643767755514249527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G021082P08AtanPositive.lo) = N3.frac (1557361166308) 1099511627776 := root129_rdn_cert (1557361166308 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1557361166310 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20884973945083214640119163897843621416954953012261582788397414464506078849788860093492354345411319937914047605354307597956070994649944971942720178224897976872948187159284604721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9473448285990912131468348272330212426354433758092757159415700738112502889877198178896025042832896261104987977475505319322739124710597857617997262016236275613317128443444330495 rfl
  have hInt17 : (20884973945083214640119163897843621416954953012261582788397414464506078849788860093492354345411319937914047605354307597956070994649944971942720178224897976872948187159284604721 : Int) * 1099511627776 ≤ (1557361166310 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5271539707277258922006064717029707954805430338308228184811785229476531796027658353575665088049139014781181091177089020538280007400342895390721090510107916386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G021082P08AtanPositive.hi) = N3.frac (1557361166310) 1099511627776 := root129_rup_cert (1557361166310 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G021082P08AtanValue.lo = N3.frac (389340291577) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G021082P08AtanValue.hi = N3.frac (778680583155) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1557361166308 : Int) * 274877906944 = (389340291577 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G021082P08AtanPositive.lo) = q11EdgeS002G021082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1557361166310 : Int) * 549755813888 = (778680583155 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G021082P08AtanPositive.hi) = q11EdgeS002G021082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G021082P08 : EV := ⟨⟨((-99692858049 : Rat) / 137438953472), ((-797542864363 : Rat) / 1099511627776)⟩, ⟨((158125927667 : Rat) / 1099511627776), ((158125927691 : Rat) / 1099511627776)⟩, ⟨((389340291577 : Rat) / 274877906944), ((778680583155 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G021082P08AtU_exact : edge q11EdgeS002G021082P08U q11EdgeS002G021082Y = q11EdgeS002G021082P08 := by
  refine q11Edge082_exact q11EdgeS002G021082P08U q11EdgeS002G021082Y q11EdgeS002G021082P08LogArgument q11EdgeS002G021082P08AtanArgument q11EdgeS002G021082P08LogValue q11EdgeS002G021082P08AtanValue q11EdgeS002G021082P08
    q11EdgeS002G021082P08LogArgument_exact q11EdgeS002G021082P08AtanArgument_exact q11EdgeS002G021082P08LogValue_exact q11EdgeS002G021082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P08U = N3.frac (5739398077235771187671) (5030425598317546645000) := rfl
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
  have hInt18 : (0 : Int) * 5030425598317546645000 ≤ (5739398077235771187671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5739398077235771187671 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G021082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006085119663509329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006085119663509328 rfl
  have hInt22 : (0 : Int) * 1006085119663509329 ≤ (178636435330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178636435330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G021082P08LogValue.lo = N3.frac (158125927667) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G021082P08LogValue.hi = N3.frac (158125927691) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (158125927667 : Int) * (1099511627776 : Int) = (158125927667 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P08LogValue.lo) = N3.frac (158125927667) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (158125927691 : Int) * (1099511627776 : Int) = (158125927691 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P08LogValue.hi) = N3.frac (158125927691) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G021082P08AtanValue.lo = N3.frac (389340291577) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G021082P08AtanValue.hi = N3.frac (778680583155) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((158125927667 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-941385700109 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P08LogValue.lo) - (1 : Rat)) = N3.frac (-941385700109) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5739398077235771187671 : Int) * (-941385700109 : Int) * (5531011438012184438586757611520000 : Int) = (-5402987277142844914964194764156139 : Int) * 5030425598317546645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P08LogValue.lo) - (1 : Rat))) = N3.frac (-5402987277142844914964194764156139) (5531011438012184438586757611520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2160551342973509546322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (178636435330000000 : Int) * (389340291577 : Int) * (2160551342973509546322952192 : Int) = (543362201700453939182890625 : Int) * 1006085119663509329 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G021082Y * q11EdgeS002G021082P08AtanValue.lo) = N3.frac (543362201700453939182890625) (2160551342973509546322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2160551342973509546322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5402987277142844914964194764156139 : Int) * 2160551342973509546322952192 + (543362201700453939182890625 : Int) * 5531011438012184438586757611520000) * (5531011438012184438586757611520000 : Int) = (-4011980040789682830655994764156139 : Int) * 5531011438012184438586757611520000 * 2160551342973509546322952192 := rfl
  have hBridge57 : ((q11EdgeS002G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P08AtanValue.lo)) = N3.frac (-4011980040789682830655994764156139) (5531011438012184438586757611520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((158125927691 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-941385700085 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P08LogValue.hi) - (1 : Rat)) = N3.frac (-941385700085) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1106202287602436887717351522304000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5739398077235771187671 : Int) * (-941385700085 : Int) * (1106202287602436887717351522304000 : Int) = (-1080597455401019872222107251130407 : Int) * 5030425598317546645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P08LogValue.hi) - (1 : Rat))) = N3.frac (-1080597455401019872222107251130407) (1106202287602436887717351522304000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4321102685947019092645904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (178636435330000000 : Int) * (778680583155 : Int) * (4321102685947019092645904384 : Int) = (1086724403402303475516796875 : Int) * 1006085119663509329 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G021082Y * q11EdgeS002G021082P08AtanValue.hi) = N3.frac (1086724403402303475516796875) (4321102685947019092645904384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1106202287602436887717351522304000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4321102685947019092645904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1106202287602436887717351522304000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1080597455401019872222107251130407 : Int) * 4321102685947019092645904384 + (1086724403402303475516796875 : Int) * 1106202287602436887717351522304000) * (1106202287602436887717351522304000 : Int) = (-802396008130030182489807251130407 : Int) * 1106202287602436887717351522304000 * 4321102685947019092645904384 := rfl
  have hBridge77 : ((q11EdgeS002G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P08AtanValue.hi)) = N3.frac (-802396008130030182489807251130407) (1106202287602436887717351522304000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5531011438012184438586757611520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-797542864392 : Int) * 5531011438012184438586757611520000 ≤ (-4011980040789682830655994764156139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3665482146158920861619566082523136 rfl
  have hInt80 : (-4011980040789682830655994764156139 : Int) * 1099511627776 < ((-797542864392 : Int)+1) * 5531011438012184438586757611520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1865529291853263576967191528996863 rfl
  have hBridge81 : (rdn ((q11EdgeS002G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P08AtanValue.lo))) = N3.frac (-797542864392) 1099511627776 := root129_rdn_cert (-797542864392 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1106202287602436887717351522304000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-797542864363 : Int)-1) * 1106202287602436887717351522304000 < (-802396008130030182489807251130407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 442825679251679503326176155271167 rfl
  have hInt84 : (-802396008130030182489807251130407 : Int) * 1099511627776 ≤ (-797542864363 : Int) * 1106202287602436887717351522304000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 663376608350757384391175367032832 rfl
  have hBridge85 : (rup ((q11EdgeS002G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P08AtanValue.hi))) = N3.frac (-797542864363) 1099511627776 := root129_rup_cert (-797542864363 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G021082P08.g.lo = N3.frac (-99692858049) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-797542864392 : Int) * 137438953472 = (-99692858049 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P08AtanValue.lo))) = q11EdgeS002G021082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G021082P08.g.hi = N3.frac (-797542864363) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-797542864363 : Int) * 1099511627776 = (-797542864363 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P08AtanValue.hi))) = q11EdgeS002G021082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G021082P08.l.lo = N3.frac (158125927667) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (158125927667 : Int) * 1099511627776 = (158125927667 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P08LogValue.lo) = q11EdgeS002G021082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G021082P08.l.hi = N3.frac (158125927691) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (158125927691 : Int) * 1099511627776 = (158125927691 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P08LogValue.hi) = q11EdgeS002G021082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G021082P08.a.lo = N3.frac (389340291577) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (389340291577 : Int) * 274877906944 = (389340291577 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G021082P08AtanValue.lo = q11EdgeS002G021082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G021082P08.a.hi = N3.frac (778680583155) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (778680583155 : Int) * 549755813888 = (778680583155 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G021082P08AtanValue.hi = q11EdgeS002G021082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G021082P08_exact : edge (q11EdgeS002G021082X - pinnedEdge 8) q11EdgeS002G021082Y = q11EdgeS002G021082P08 := by
  rw [q11EdgeS002G021082P08U_exact]
  exact q11EdgeS002G021082P08AtU_exact

end Li2Lean.P0.Q11Data
end
