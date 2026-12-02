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
def q11EdgeS002G021082P04U : Rat := ((8254610876394544510171 : Rat) / 5030425598317546645000)
def q11EdgeS002G021082P04LogArgument : Rat := ((68936375121376341990825423810098074322449241 : Rat) / 25305181700208447147234873291750756025000000)
def q11EdgeS002G021082P04AtanArgument : Rat := ((8254610876394544510171 : Rat) / 893182176650000000000)
theorem q11EdgeS002G021082P04U_exact : q11EdgeS002G021082X - pinnedEdge 4 = q11EdgeS002G021082P04U := by
  have hBridge1 : q11EdgeS002G021082X = N3.frac (12027430075132704493921) (5030425598317546645000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027430075132704493921 : Int) * 32 - (24 : Int) * 5030425598317546645000) * (5030425598317546645000 : Int) = (8254610876394544510171 : Int) * 5030425598317546645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G021082X - pinnedEdge 4) = N3.frac (8254610876394544510171) (5030425598317546645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G021082P04U = N3.frac (8254610876394544510171) (5030425598317546645000) := rfl
  have hInt9 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8254610876394544510171 : Int) * 5030425598317546645000 = (8254610876394544510171 : Int) * 5030425598317546645000 := rfl
  have hBridge12 : (q11EdgeS002G021082X - pinnedEdge 4) = q11EdgeS002G021082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G021082P04LogArgument_exact : q11EdgeS002G021082P04U ^ 2 + q11EdgeS002G021082Y ^ 2 = q11EdgeS002G021082P04LogArgument := by
  have hBridge1 : q11EdgeS002G021082P04U = N3.frac (8254610876394544510171) (5030425598317546645000) := rfl
  have hInt2 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8254610876394544510171 : Int) * (8254610876394544510171 : Int) * (25305181700208447147234873291750756025000000 : Int) = (68138600720691110185602923810098074322449241 : Int) * 5030425598317546645000 * 5030425598317546645000 := rfl
  have hBridge6 : (q11EdgeS002G021082P04U * q11EdgeS002G021082P04U) = N3.frac (68138600720691110185602923810098074322449241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P04U ^ 2) = (q11EdgeS002G021082P04U * q11EdgeS002G021082P04U) := pow_two q11EdgeS002G021082P04U
  have hBridge8 : (q11EdgeS002G021082P04U ^ 2) = N3.frac (68138600720691110185602923810098074322449241) (25305181700208447147234873291750756025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68138600720691110185602923810098074322449241 : Int) * 1012207268008337885889394931670030241 + (31910976027409272208900000000000000 : Int) * 25305181700208447147234873291750756025000000) * (25305181700208447147234873291750756025000000 : Int) = (68936375121376341990825423810098074322449241 : Int) * 25305181700208447147234873291750756025000000 * 1012207268008337885889394931670030241 := rfl
  have hBridge21 : ((q11EdgeS002G021082P04U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = N3.frac (68936375121376341990825423810098074322449241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G021082P04LogArgument = N3.frac (68936375121376341990825423810098074322449241) (25305181700208447147234873291750756025000000) := rfl
  have hInt23 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68936375121376341990825423810098074322449241 : Int) * 25305181700208447147234873291750756025000000 = (68936375121376341990825423810098074322449241 : Int) * 25305181700208447147234873291750756025000000 := rfl
  have hBridge26 : ((q11EdgeS002G021082P04U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = q11EdgeS002G021082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G021082P04AtanArgument_exact : q11EdgeS002G021082P04U / q11EdgeS002G021082Y = q11EdgeS002G021082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G021082P04U = N3.frac (8254610876394544510171) (5030425598317546645000) := rfl
  have hBridge2 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (178636435330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8254610876394544510171 : Int) * 1006085119663509329 * (893182176650000000000 : Int) = (8254610876394544510171 : Int) * 5030425598317546645000 * (178636435330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G021082P04U / q11EdgeS002G021082Y) = N3.frac (8254610876394544510171) (893182176650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G021082P04AtanArgument = N3.frac (8254610876394544510171) (893182176650000000000) := rfl
  have hInt10 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8254610876394544510171 : Int) * 893182176650000000000 = (8254610876394544510171 : Int) * 893182176650000000000 := rfl
  have hBridge13 : (q11EdgeS002G021082P04U / q11EdgeS002G021082Y) = q11EdgeS002G021082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G021082P04LogK : Int := 2
def q11EdgeS002G021082P04LogDown : Rat := ((374411192343 : Rat) / 549755813888)
def q11EdgeS002G021082P04LogUp : Rat := ((748822384687 : Rat) / 1099511627776)
def q11EdgeS002G021082P04LogY : Rat := ((-175344621545 : Rat) / 924167006231)
theorem q11EdgeS002G021082P04LogK_exact : logRed q11EdgeS002G021082P04LogArgument = q11EdgeS002G021082P04LogK := by
  have hBridge1 : q11EdgeS002G021082P04LogArgument = N3.frac (68936375121376341990825423810098074322449241) (25305181700208447147234873291750756025000000) := rfl
  have hInt2 : (25305181700208447147234873291750756025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9774413444627373536731408309066783396535639 : Int) * 68936375121376341990825423810098074322449241 + (26627456771223519371367534453767627754112673 : Int) * 25305181700208447147234873291750756025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G021082P04LogArgument.num = (68936375121376341990825423810098074322449241 : Int) ∧ q11EdgeS002G021082P04LogArgument.den = (25305181700208447147234873291750756025000000 : Nat) := N3.canonical hInt2 (-9774413444627373536731408309066783396535639) (26627456771223519371367534453767627754112673) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68936375121376341990825423810098074322449241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68936375121376341990825423810098074322449241 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68936375121376341990825423810098074322449241 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25305181700208447147234873291750756025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25305181700208447147234873291750756025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25305181700208447147234873291750756025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50610363400416894294469746583501512050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68936375121376341990825423810098074322449241 : Int) * 1 * (50610363400416894294469746583501512050000000 : Int) = (68936375121376341990825423810098074322449241 : Int) * 25305181700208447147234873291750756025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G021082P04LogArgument / pow2z (1 : Int)) = N3.frac (68936375121376341990825423810098074322449241) (50610363400416894294469746583501512050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50610363400416894294469746583501512050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50610363400416894294469746583501512049999999 rfl
  have hInt41 : (4 : Int) * 50610363400416894294469746583501512050000000 < (68936375121376341990825423810098074322449241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4367671762461448794597285096288174767347722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G021082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G021082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G021082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68936375121376341990825423810098074322449241 : Int) - (Nat.log2 25305181700208447147234873291750756025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G021082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G021082P04LogDown_exact : rdn (q11EdgeS002G021082P04LogArgument / pow2z q11EdgeS002G021082P04LogK) = q11EdgeS002G021082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G021082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G021082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P04LogArgument = N3.frac (68936375121376341990825423810098074322449241) (25305181700208447147234873291750756025000000) := rfl
  have hInt10 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101220726800833788588939493167003024100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68936375121376341990825423810098074322449241 : Int) * 1 * (101220726800833788588939493167003024100000000 : Int) = (68936375121376341990825423810098074322449241 : Int) * 25305181700208447147234873291750756025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P04LogArgument / pow2z q11EdgeS002G021082P04LogK) = N3.frac (68936375121376341990825423810098074322449241) (101220726800833788588939493167003024100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101220726800833788588939493167003024100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (748822384686 : Int) * 101220726800833788588939493167003024100000000 ≤ (68936375121376341990825423810098074322449241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30982011535275914206594650143664338445718016 rfl
  have hInt18 : (68936375121376341990825423810098074322449241 : Int) * 1099511627776 < ((748822384686 : Int)+1) * 101220726800833788588939493167003024100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70238715265557874382344843023338685654281983 rfl
  have hBridge19 : (rdn (q11EdgeS002G021082P04LogArgument / pow2z q11EdgeS002G021082P04LogK)) = N3.frac (748822384686) 1099511627776 := root129_rdn_cert (748822384686 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082P04LogDown = N3.frac (374411192343) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (748822384686 : Int) * 549755813888 = (374411192343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G021082P04LogArgument / pow2z q11EdgeS002G021082P04LogK)) = q11EdgeS002G021082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082P04LogUp_exact : rup (q11EdgeS002G021082P04LogArgument / pow2z q11EdgeS002G021082P04LogK) = q11EdgeS002G021082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G021082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G021082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P04LogArgument = N3.frac (68936375121376341990825423810098074322449241) (25305181700208447147234873291750756025000000) := rfl
  have hInt10 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101220726800833788588939493167003024100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68936375121376341990825423810098074322449241 : Int) * 1 * (101220726800833788588939493167003024100000000 : Int) = (68936375121376341990825423810098074322449241 : Int) * 25305181700208447147234873291750756025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P04LogArgument / pow2z q11EdgeS002G021082P04LogK) = N3.frac (68936375121376341990825423810098074322449241) (101220726800833788588939493167003024100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101220726800833788588939493167003024100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((748822384687 : Int)-1) * 101220726800833788588939493167003024100000000 < (68936375121376341990825423810098074322449241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30982011535275914206594650143664338445718015 rfl
  have hInt18 : (68936375121376341990825423810098074322449241 : Int) * 1099511627776 ≤ (748822384687 : Int) * 101220726800833788588939493167003024100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70238715265557874382344843023338685654281984 rfl
  have hBridge19 : (rup (q11EdgeS002G021082P04LogArgument / pow2z q11EdgeS002G021082P04LogK)) = N3.frac (748822384687) 1099511627776 := root129_rup_cert (748822384687 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082P04LogUp = N3.frac (748822384687) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (748822384687 : Int) * 1099511627776 = (748822384687 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G021082P04LogArgument / pow2z q11EdgeS002G021082P04LogK)) = q11EdgeS002G021082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082P04LogY_exact : logCoordinate q11EdgeS002G021082P04LogDown = q11EdgeS002G021082P04LogY := by
  have hBridge1 : q11EdgeS002G021082P04LogDown = N3.frac (374411192343) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((374411192343 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-175344621545 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G021082P04LogDown - (1 : Rat)) = N3.frac (-175344621545) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((374411192343 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (924167006231 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G021082P04LogDown + (1 : Rat)) = N3.frac (924167006231) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-175344621545 : Int) * 549755813888 * (924167006231 : Int) = (-175344621545 : Int) * 549755813888 * (924167006231 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G021082P04LogDown - (1 : Rat)) / (q11EdgeS002G021082P04LogDown + (1 : Rat))) = N3.frac (-175344621545) (924167006231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G021082P04LogDown = ((q11EdgeS002G021082P04LogDown - (1 : Rat)) / (q11EdgeS002G021082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G021082P04LogDown = N3.frac (-175344621545) (924167006231) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G021082P04LogY = N3.frac (-175344621545) (924167006231) := rfl
  have hInt23 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-175344621545 : Int) * 924167006231 = (-175344621545 : Int) * 924167006231 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G021082P04LogDown = q11EdgeS002G021082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G021082P04LogH0 : Rat := ((45544321494631829995157858696119220995744219128576821950464385839398147183390793416412353467002742454669438353542794065124 : Rat) / 44992465398052997293763708565912190257013131141644437886642465870049495739838571422080045063047473112673281530622817897299)
def q11EdgeS002G021082P04LogH1 : Rat := ((17949028480199652322850548802433436887527598241778713142320640987655583402348267195411471142092673 : Rat) / 52679163726067505237144258112472662576543465908994582769842525744108733304386031044746530137441059)
def q11EdgeS002G021082P04LogH2 : Rat := ((63310768413259282607128983178122962510802056096528167289804075164751549344 : Rat) / 308395446473790675597303251767165455726590460955580291740768624799447836095)
def q11EdgeS002G021082P04LogH3 : Rat := ((10614018817617792074093386579465318765071585314297 : Rat) / 72216599261393380974301918704024328982546633251779)
def q11EdgeS002G021082P04LogH4 : Rat := ((9671642836208494624762196 : Rat) / 84554380885190950089710739)
def q11EdgeS002G021082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082P04LogP1 : Rat := ((30745736304759278187025 : Rat) / 854084655405969192825361)
def q11EdgeS002G021082P04LogP2 : Rat := ((945300300921792714255876191876491970878350625 : Rat) / 729460598599933141154564835394185141237844780321)
def q11EdgeS002G021082P04LogP3 : Rat := ((29063953780951032818137676686299384620119859435069073159372275640625 : Rat) / 623021103987455910297582326802354456013314062536525841900542676362520881)
def q11EdgeS002G021082P04LogP4 : Rat := ((893592658922831859497489889942626260818897417474917908593801239589154190085462320437890625 : Rat) / 532112764909772780173174324368410733096398645545399825958005310546552861660464960047944748863041)
def q11EdgeS002G021082P04LogP5 : Rat := ((27474164255110086451045579069740132355537251146292154774671998584444266099112766377412607026714781197865244140625 : Rat) / 454469347455080780745087965312244346030435668097418564511540059293429249897359307293737828919671445582558399299220382801)
def q11EdgeS002G021082P04LogP6 : Rat := ((844713409381257836140137625195552638901120271725716184816228616898278334342358052130776367664624367302244818883922024121352754150390625 : Rat) / 388155296013748350770006773737045627078387680089301922330949540437411341036289687749492157313559437607350662366419029067343866694656501161016161)
theorem q11EdgeS002G021082P04LogH6_exact : hsum (q11EdgeS002G021082P04LogY ^ 2) 6 0 = q11EdgeS002G021082P04LogH6 := by
  have hBridge1 : q11EdgeS002G021082P04LogY = N3.frac (-175344621545) (924167006231) := rfl
  have hInt2 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175344621545 : Int) * (-175344621545 : Int) * (854084655405969192825361 : Int) = (30745736304759278187025 : Int) * 924167006231 * 924167006231 := rfl
  have hBridge6 : (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) = N3.frac (30745736304759278187025) (854084655405969192825361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P04LogY ^ 2) = (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) := pow_two q11EdgeS002G021082P04LogY
  have hBridge8 : (q11EdgeS002G021082P04LogY ^ 2) = N3.frac (30745736304759278187025) (854084655405969192825361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G021082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G021082P04LogH5_exact : hsum (q11EdgeS002G021082P04LogY ^ 2) 5 1 = q11EdgeS002G021082P04LogH5 := by
  have hBridge1 : q11EdgeS002G021082P04LogY = N3.frac (-175344621545) (924167006231) := rfl
  have hInt2 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175344621545 : Int) * (-175344621545 : Int) * (854084655405969192825361 : Int) = (30745736304759278187025 : Int) * 924167006231 * 924167006231 := rfl
  have hBridge6 : (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) = N3.frac (30745736304759278187025) (854084655405969192825361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P04LogY ^ 2) = (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) := pow_two q11EdgeS002G021082P04LogY
  have hBridge8 : (q11EdgeS002G021082P04LogY ^ 2) = N3.frac (30745736304759278187025) (854084655405969192825361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30745736304759278187025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 854084655405969192825361 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G021082P04LogY ^ 2) * q11EdgeS002G021082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082P04LogY ^ 2) * q11EdgeS002G021082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082P04LogY ^ 2) * q11EdgeS002G021082P04LogH6)) = q11EdgeS002G021082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P04LogY ^ 2) 5 0 q11EdgeS002G021082P04LogH6 q11EdgeS002G021082P04LogH5 q11EdgeS002G021082P04LogH6_exact hBridge32
theorem q11EdgeS002G021082P04LogH4_exact : hsum (q11EdgeS002G021082P04LogY ^ 2) 4 2 = q11EdgeS002G021082P04LogH4 := by
  have hBridge1 : q11EdgeS002G021082P04LogY = N3.frac (-175344621545) (924167006231) := rfl
  have hInt2 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175344621545 : Int) * (-175344621545 : Int) * (854084655405969192825361 : Int) = (30745736304759278187025 : Int) * 924167006231 * 924167006231 := rfl
  have hBridge6 : (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) = N3.frac (30745736304759278187025) (854084655405969192825361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P04LogY ^ 2) = (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) := pow_two q11EdgeS002G021082P04LogY
  have hBridge8 : (q11EdgeS002G021082P04LogY ^ 2) = N3.frac (30745736304759278187025) (854084655405969192825361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P04LogH4 = N3.frac (9671642836208494624762196) (84554380885190950089710739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9394931209465661121078971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30745736304759278187025 : Int) * (1 : Int) * (9394931209465661121078971 : Int) = (30745736304759278187025 : Int) * 854084655405969192825361 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G021082P04LogY ^ 2) * q11EdgeS002G021082P04LogH5) = N3.frac (30745736304759278187025) (9394931209465661121078971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9394931209465661121078971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84554380885190950089710739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9394931209465661121078971 + (30745736304759278187025 : Int) * 9) * (84554380885190950089710739 : Int) = (9671642836208494624762196 : Int) * 9 * 9394931209465661121078971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082P04LogY ^ 2) * q11EdgeS002G021082P04LogH5)) = N3.frac (9671642836208494624762196) (84554380885190950089710739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84554380885190950089710739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84554380885190950089710739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9671642836208494624762196 : Int) * 84554380885190950089710739 = (9671642836208494624762196 : Int) * 84554380885190950089710739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082P04LogY ^ 2) * q11EdgeS002G021082P04LogH5)) = q11EdgeS002G021082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P04LogY ^ 2) 4 1 q11EdgeS002G021082P04LogH5 q11EdgeS002G021082P04LogH4 q11EdgeS002G021082P04LogH5_exact hBridge32
theorem q11EdgeS002G021082P04LogH3_exact : hsum (q11EdgeS002G021082P04LogY ^ 2) 3 3 = q11EdgeS002G021082P04LogH3 := by
  have hBridge1 : q11EdgeS002G021082P04LogY = N3.frac (-175344621545) (924167006231) := rfl
  have hInt2 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175344621545 : Int) * (-175344621545 : Int) * (854084655405969192825361 : Int) = (30745736304759278187025 : Int) * 924167006231 * 924167006231 := rfl
  have hBridge6 : (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) = N3.frac (30745736304759278187025) (854084655405969192825361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P04LogY ^ 2) = (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) := pow_two q11EdgeS002G021082P04LogY
  have hBridge8 : (q11EdgeS002G021082P04LogY ^ 2) = N3.frac (30745736304759278187025) (854084655405969192825361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P04LogH3 = N3.frac (10614018817617792074093386579465318765071585314297) (72216599261393380974301918704024328982546633251779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P04LogH4 = N3.frac (9671642836208494624762196) (84554380885190950089710739) := rfl
  have hInt19 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84554380885190950089710739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72216599261393380974301918704024328982546633251779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30745736304759278187025 : Int) * (9671642836208494624762196 : Int) * (72216599261393380974301918704024328982546633251779 : Int) = (297361780275880506335969621747557481850637706900 : Int) * 854084655405969192825361 * 84554380885190950089710739 := rfl
  have hBridge23 : ((q11EdgeS002G021082P04LogY ^ 2) * q11EdgeS002G021082P04LogH4) = N3.frac (297361780275880506335969621747557481850637706900) (72216599261393380974301918704024328982546633251779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72216599261393380974301918704024328982546633251779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72216599261393380974301918704024328982546633251779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72216599261393380974301918704024328982546633251779 + (297361780275880506335969621747557481850637706900 : Int) * 7) * (72216599261393380974301918704024328982546633251779 : Int) = (10614018817617792074093386579465318765071585314297 : Int) * 7 * 72216599261393380974301918704024328982546633251779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082P04LogY ^ 2) * q11EdgeS002G021082P04LogH4)) = N3.frac (10614018817617792074093386579465318765071585314297) (72216599261393380974301918704024328982546633251779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72216599261393380974301918704024328982546633251779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72216599261393380974301918704024328982546633251779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10614018817617792074093386579465318765071585314297 : Int) * 72216599261393380974301918704024328982546633251779 = (10614018817617792074093386579465318765071585314297 : Int) * 72216599261393380974301918704024328982546633251779 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082P04LogY ^ 2) * q11EdgeS002G021082P04LogH4)) = q11EdgeS002G021082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P04LogY ^ 2) 3 2 q11EdgeS002G021082P04LogH4 q11EdgeS002G021082P04LogH3 q11EdgeS002G021082P04LogH4_exact hBridge32
theorem q11EdgeS002G021082P04LogH2_exact : hsum (q11EdgeS002G021082P04LogY ^ 2) 2 4 = q11EdgeS002G021082P04LogH2 := by
  have hBridge1 : q11EdgeS002G021082P04LogY = N3.frac (-175344621545) (924167006231) := rfl
  have hInt2 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175344621545 : Int) * (-175344621545 : Int) * (854084655405969192825361 : Int) = (30745736304759278187025 : Int) * 924167006231 * 924167006231 := rfl
  have hBridge6 : (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) = N3.frac (30745736304759278187025) (854084655405969192825361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P04LogY ^ 2) = (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) := pow_two q11EdgeS002G021082P04LogY
  have hBridge8 : (q11EdgeS002G021082P04LogY ^ 2) = N3.frac (30745736304759278187025) (854084655405969192825361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P04LogH2 = N3.frac (63310768413259282607128983178122962510802056096528167289804075164751549344) (308395446473790675597303251767165455726590460955580291740768624799447836095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P04LogH3 = N3.frac (10614018817617792074093386579465318765071585314297) (72216599261393380974301918704024328982546633251779) := rfl
  have hInt19 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72216599261393380974301918704024328982546633251779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61679089294758135119460650353433091145318092191116058348153724959889567219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30745736304759278187025 : Int) * (10614018817617792074093386579465318765071585314297 : Int) * (61679089294758135119460650353433091145318092191116058348153724959889567219 : Int) = (326335823700229497533666564937974273096792781082421788330070040972396425 : Int) * 854084655405969192825361 * 72216599261393380974301918704024328982546633251779 := rfl
  have hBridge23 : ((q11EdgeS002G021082P04LogY ^ 2) * q11EdgeS002G021082P04LogH3) = N3.frac (326335823700229497533666564937974273096792781082421788330070040972396425) (61679089294758135119460650353433091145318092191116058348153724959889567219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61679089294758135119460650353433091145318092191116058348153724959889567219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (308395446473790675597303251767165455726590460955580291740768624799447836095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61679089294758135119460650353433091145318092191116058348153724959889567219 + (326335823700229497533666564937974273096792781082421788330070040972396425 : Int) * 5) * (308395446473790675597303251767165455726590460955580291740768624799447836095 : Int) = (63310768413259282607128983178122962510802056096528167289804075164751549344 : Int) * 5 * 61679089294758135119460650353433091145318092191116058348153724959889567219 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082P04LogY ^ 2) * q11EdgeS002G021082P04LogH3)) = N3.frac (63310768413259282607128983178122962510802056096528167289804075164751549344) (308395446473790675597303251767165455726590460955580291740768624799447836095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (308395446473790675597303251767165455726590460955580291740768624799447836095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (308395446473790675597303251767165455726590460955580291740768624799447836095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63310768413259282607128983178122962510802056096528167289804075164751549344 : Int) * 308395446473790675597303251767165455726590460955580291740768624799447836095 = (63310768413259282607128983178122962510802056096528167289804075164751549344 : Int) * 308395446473790675597303251767165455726590460955580291740768624799447836095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082P04LogY ^ 2) * q11EdgeS002G021082P04LogH3)) = q11EdgeS002G021082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P04LogY ^ 2) 2 3 q11EdgeS002G021082P04LogH3 q11EdgeS002G021082P04LogH2 q11EdgeS002G021082P04LogH3_exact hBridge32
theorem q11EdgeS002G021082P04LogH1_exact : hsum (q11EdgeS002G021082P04LogY ^ 2) 1 5 = q11EdgeS002G021082P04LogH1 := by
  have hBridge1 : q11EdgeS002G021082P04LogY = N3.frac (-175344621545) (924167006231) := rfl
  have hInt2 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175344621545 : Int) * (-175344621545 : Int) * (854084655405969192825361 : Int) = (30745736304759278187025 : Int) * 924167006231 * 924167006231 := rfl
  have hBridge6 : (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) = N3.frac (30745736304759278187025) (854084655405969192825361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P04LogY ^ 2) = (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) := pow_two q11EdgeS002G021082P04LogY
  have hBridge8 : (q11EdgeS002G021082P04LogY ^ 2) = N3.frac (30745736304759278187025) (854084655405969192825361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P04LogH1 = N3.frac (17949028480199652322850548802433436887527598241778713142320640987655583402348267195411471142092673) (52679163726067505237144258112472662576543465908994582769842525744108733304386031044746530137441059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P04LogH2 = N3.frac (63310768413259282607128983178122962510802056096528167289804075164751549344) (308395446473790675597303251767165455726590460955580291740768624799447836095) := rfl
  have hInt19 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (308395446473790675597303251767165455726590460955580291740768624799447836095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52679163726067505237144258112472662576543465908994582769842525744108733304386031044746530137441059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30745736304759278187025 : Int) * (63310768413259282607128983178122962510802056096528167289804075164751549344 : Int) * (52679163726067505237144258112472662576543465908994582769842525744108733304386031044746530137441059 : Int) = (389307238177150577135796098275882695346442938780518885706465739619338967552923513829294429612320 : Int) * 854084655405969192825361 * 308395446473790675597303251767165455726590460955580291740768624799447836095 := rfl
  have hBridge23 : ((q11EdgeS002G021082P04LogY ^ 2) * q11EdgeS002G021082P04LogH2) = N3.frac (389307238177150577135796098275882695346442938780518885706465739619338967552923513829294429612320) (52679163726067505237144258112472662576543465908994582769842525744108733304386031044746530137441059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52679163726067505237144258112472662576543465908994582769842525744108733304386031044746530137441059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52679163726067505237144258112472662576543465908994582769842525744108733304386031044746530137441059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52679163726067505237144258112472662576543465908994582769842525744108733304386031044746530137441059 + (389307238177150577135796098275882695346442938780518885706465739619338967552923513829294429612320 : Int) * 3) * (52679163726067505237144258112472662576543465908994582769842525744108733304386031044746530137441059 : Int) = (17949028480199652322850548802433436887527598241778713142320640987655583402348267195411471142092673 : Int) * 3 * 52679163726067505237144258112472662576543465908994582769842525744108733304386031044746530137441059 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082P04LogY ^ 2) * q11EdgeS002G021082P04LogH2)) = N3.frac (17949028480199652322850548802433436887527598241778713142320640987655583402348267195411471142092673) (52679163726067505237144258112472662576543465908994582769842525744108733304386031044746530137441059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52679163726067505237144258112472662576543465908994582769842525744108733304386031044746530137441059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52679163726067505237144258112472662576543465908994582769842525744108733304386031044746530137441059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17949028480199652322850548802433436887527598241778713142320640987655583402348267195411471142092673 : Int) * 52679163726067505237144258112472662576543465908994582769842525744108733304386031044746530137441059 = (17949028480199652322850548802433436887527598241778713142320640987655583402348267195411471142092673 : Int) * 52679163726067505237144258112472662576543465908994582769842525744108733304386031044746530137441059 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082P04LogY ^ 2) * q11EdgeS002G021082P04LogH2)) = q11EdgeS002G021082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P04LogY ^ 2) 1 4 q11EdgeS002G021082P04LogH2 q11EdgeS002G021082P04LogH1 q11EdgeS002G021082P04LogH2_exact hBridge32
theorem q11EdgeS002G021082P04LogH0_exact : hsum (q11EdgeS002G021082P04LogY ^ 2) 0 6 = q11EdgeS002G021082P04LogH0 := by
  have hBridge1 : q11EdgeS002G021082P04LogY = N3.frac (-175344621545) (924167006231) := rfl
  have hInt2 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175344621545 : Int) * (-175344621545 : Int) * (854084655405969192825361 : Int) = (30745736304759278187025 : Int) * 924167006231 * 924167006231 := rfl
  have hBridge6 : (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) = N3.frac (30745736304759278187025) (854084655405969192825361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P04LogY ^ 2) = (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) := pow_two q11EdgeS002G021082P04LogY
  have hBridge8 : (q11EdgeS002G021082P04LogY ^ 2) = N3.frac (30745736304759278187025) (854084655405969192825361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P04LogH0 = N3.frac (45544321494631829995157858696119220995744219128576821950464385839398147183390793416412353467002742454669438353542794065124) (44992465398052997293763708565912190257013131141644437886642465870049495739838571422080045063047473112673281530622817897299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P04LogH1 = N3.frac (17949028480199652322850548802433436887527598241778713142320640987655583402348267195411471142092673) (52679163726067505237144258112472662576543465908994582769842525744108733304386031044746530137441059) := rfl
  have hInt19 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52679163726067505237144258112472662576543465908994582769842525744108733304386031044746530137441059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44992465398052997293763708565912190257013131141644437886642465870049495739838571422080045063047473112673281530622817897299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30745736304759278187025 : Int) * (17949028480199652322850548802433436887527598241778713142320640987655583402348267195411471142092673 : Int) * (44992465398052997293763708565912190257013131141644437886642465870049495739838571422080045063047473112673281530622817897299 : Int) = (551856096578832701394150130207030738731087986932384063821919969348651443552221994332308403955269341996156822919976167825 : Int) * 854084655405969192825361 * 52679163726067505237144258112472662576543465908994582769842525744108733304386031044746530137441059 := rfl
  have hBridge23 : ((q11EdgeS002G021082P04LogY ^ 2) * q11EdgeS002G021082P04LogH1) = N3.frac (551856096578832701394150130207030738731087986932384063821919969348651443552221994332308403955269341996156822919976167825) (44992465398052997293763708565912190257013131141644437886642465870049495739838571422080045063047473112673281530622817897299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44992465398052997293763708565912190257013131141644437886642465870049495739838571422080045063047473112673281530622817897299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44992465398052997293763708565912190257013131141644437886642465870049495739838571422080045063047473112673281530622817897299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44992465398052997293763708565912190257013131141644437886642465870049495739838571422080045063047473112673281530622817897299 + (551856096578832701394150130207030738731087986932384063821919969348651443552221994332308403955269341996156822919976167825 : Int) * 1) * (44992465398052997293763708565912190257013131141644437886642465870049495739838571422080045063047473112673281530622817897299 : Int) = (45544321494631829995157858696119220995744219128576821950464385839398147183390793416412353467002742454669438353542794065124 : Int) * 1 * 44992465398052997293763708565912190257013131141644437886642465870049495739838571422080045063047473112673281530622817897299 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082P04LogY ^ 2) * q11EdgeS002G021082P04LogH1)) = N3.frac (45544321494631829995157858696119220995744219128576821950464385839398147183390793416412353467002742454669438353542794065124) (44992465398052997293763708565912190257013131141644437886642465870049495739838571422080045063047473112673281530622817897299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44992465398052997293763708565912190257013131141644437886642465870049495739838571422080045063047473112673281530622817897299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44992465398052997293763708565912190257013131141644437886642465870049495739838571422080045063047473112673281530622817897299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45544321494631829995157858696119220995744219128576821950464385839398147183390793416412353467002742454669438353542794065124 : Int) * 44992465398052997293763708565912190257013131141644437886642465870049495739838571422080045063047473112673281530622817897299 = (45544321494631829995157858696119220995744219128576821950464385839398147183390793416412353467002742454669438353542794065124 : Int) * 44992465398052997293763708565912190257013131141644437886642465870049495739838571422080045063047473112673281530622817897299 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082P04LogY ^ 2) * q11EdgeS002G021082P04LogH1)) = q11EdgeS002G021082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P04LogY ^ 2) 0 5 q11EdgeS002G021082P04LogH1 q11EdgeS002G021082P04LogH0 q11EdgeS002G021082P04LogH1_exact hBridge32
theorem q11EdgeS002G021082P04LogP0_exact : (q11EdgeS002G021082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G021082P04LogP0 := by
  have hBridge1 : q11EdgeS002G021082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G021082P04LogP1_exact : (q11EdgeS002G021082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G021082P04LogP1 := by
  have hBridge1 : q11EdgeS002G021082P04LogP1 = N3.frac (30745736304759278187025) (854084655405969192825361) := rfl
  have hBridge2 : q11EdgeS002G021082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082P04LogY = N3.frac (-175344621545) (924167006231) := rfl
  have hInt4 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175344621545 : Int) * (-175344621545 : Int) * (854084655405969192825361 : Int) = (30745736304759278187025 : Int) * 924167006231 * 924167006231 := rfl
  have hBridge8 : (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) = N3.frac (30745736304759278187025) (854084655405969192825361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P04LogY ^ 2) = (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) := pow_two q11EdgeS002G021082P04LogY
  have hBridge10 : (q11EdgeS002G021082P04LogY ^ 2) = N3.frac (30745736304759278187025) (854084655405969192825361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30745736304759278187025 : Int) * (854084655405969192825361 : Int) = (30745736304759278187025 : Int) * 1 * 854084655405969192825361 := rfl
  have hBridge15 : (q11EdgeS002G021082P04LogP0 * (q11EdgeS002G021082P04LogY ^ 2)) = N3.frac (30745736304759278187025) (854084655405969192825361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30745736304759278187025 : Int) * 854084655405969192825361 = (30745736304759278187025 : Int) * 854084655405969192825361 := rfl
  have hBridge19 : (q11EdgeS002G021082P04LogP0 * (q11EdgeS002G021082P04LogY ^ 2)) = q11EdgeS002G021082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P04LogY ^ 2) 0 q11EdgeS002G021082P04LogP0 q11EdgeS002G021082P04LogP1 q11EdgeS002G021082P04LogP0_exact hBridge19
theorem q11EdgeS002G021082P04LogP2_exact : (q11EdgeS002G021082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G021082P04LogP2 := by
  have hBridge1 : q11EdgeS002G021082P04LogP2 = N3.frac (945300300921792714255876191876491970878350625) (729460598599933141154564835394185141237844780321) := rfl
  have hBridge2 : q11EdgeS002G021082P04LogP1 = N3.frac (30745736304759278187025) (854084655405969192825361) := rfl
  have hBridge3 : q11EdgeS002G021082P04LogY = N3.frac (-175344621545) (924167006231) := rfl
  have hInt4 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175344621545 : Int) * (-175344621545 : Int) * (854084655405969192825361 : Int) = (30745736304759278187025 : Int) * 924167006231 * 924167006231 := rfl
  have hBridge8 : (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) = N3.frac (30745736304759278187025) (854084655405969192825361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P04LogY ^ 2) = (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) := pow_two q11EdgeS002G021082P04LogY
  have hBridge10 : (q11EdgeS002G021082P04LogY ^ 2) = N3.frac (30745736304759278187025) (854084655405969192825361) := hBridge9.trans hBridge8
  have hInt11 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (729460598599933141154564835394185141237844780321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30745736304759278187025 : Int) * (30745736304759278187025 : Int) * (729460598599933141154564835394185141237844780321 : Int) = (945300300921792714255876191876491970878350625 : Int) * 854084655405969192825361 * 854084655405969192825361 := rfl
  have hBridge15 : (q11EdgeS002G021082P04LogP1 * (q11EdgeS002G021082P04LogY ^ 2)) = N3.frac (945300300921792714255876191876491970878350625) (729460598599933141154564835394185141237844780321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (729460598599933141154564835394185141237844780321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (729460598599933141154564835394185141237844780321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (945300300921792714255876191876491970878350625 : Int) * 729460598599933141154564835394185141237844780321 = (945300300921792714255876191876491970878350625 : Int) * 729460598599933141154564835394185141237844780321 := rfl
  have hBridge19 : (q11EdgeS002G021082P04LogP1 * (q11EdgeS002G021082P04LogY ^ 2)) = q11EdgeS002G021082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P04LogY ^ 2) 1 q11EdgeS002G021082P04LogP1 q11EdgeS002G021082P04LogP2 q11EdgeS002G021082P04LogP1_exact hBridge19
theorem q11EdgeS002G021082P04LogP3_exact : (q11EdgeS002G021082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G021082P04LogP3 := by
  have hBridge1 : q11EdgeS002G021082P04LogP3 = N3.frac (29063953780951032818137676686299384620119859435069073159372275640625) (623021103987455910297582326802354456013314062536525841900542676362520881) := rfl
  have hBridge2 : q11EdgeS002G021082P04LogP2 = N3.frac (945300300921792714255876191876491970878350625) (729460598599933141154564835394185141237844780321) := rfl
  have hBridge3 : q11EdgeS002G021082P04LogY = N3.frac (-175344621545) (924167006231) := rfl
  have hInt4 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175344621545 : Int) * (-175344621545 : Int) * (854084655405969192825361 : Int) = (30745736304759278187025 : Int) * 924167006231 * 924167006231 := rfl
  have hBridge8 : (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) = N3.frac (30745736304759278187025) (854084655405969192825361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P04LogY ^ 2) = (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) := pow_two q11EdgeS002G021082P04LogY
  have hBridge10 : (q11EdgeS002G021082P04LogY ^ 2) = N3.frac (30745736304759278187025) (854084655405969192825361) := hBridge9.trans hBridge8
  have hInt11 : (729460598599933141154564835394185141237844780321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (623021103987455910297582326802354456013314062536525841900542676362520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (945300300921792714255876191876491970878350625 : Int) * (30745736304759278187025 : Int) * (623021103987455910297582326802354456013314062536525841900542676362520881 : Int) = (29063953780951032818137676686299384620119859435069073159372275640625 : Int) * 729460598599933141154564835394185141237844780321 * 854084655405969192825361 := rfl
  have hBridge15 : (q11EdgeS002G021082P04LogP2 * (q11EdgeS002G021082P04LogY ^ 2)) = N3.frac (29063953780951032818137676686299384620119859435069073159372275640625) (623021103987455910297582326802354456013314062536525841900542676362520881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (623021103987455910297582326802354456013314062536525841900542676362520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (623021103987455910297582326802354456013314062536525841900542676362520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29063953780951032818137676686299384620119859435069073159372275640625 : Int) * 623021103987455910297582326802354456013314062536525841900542676362520881 = (29063953780951032818137676686299384620119859435069073159372275640625 : Int) * 623021103987455910297582326802354456013314062536525841900542676362520881 := rfl
  have hBridge19 : (q11EdgeS002G021082P04LogP2 * (q11EdgeS002G021082P04LogY ^ 2)) = q11EdgeS002G021082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P04LogY ^ 2) 2 q11EdgeS002G021082P04LogP2 q11EdgeS002G021082P04LogP3 q11EdgeS002G021082P04LogP2_exact hBridge19
theorem q11EdgeS002G021082P04LogP4_exact : (q11EdgeS002G021082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G021082P04LogP4 := by
  have hBridge1 : q11EdgeS002G021082P04LogP4 = N3.frac (893592658922831859497489889942626260818897417474917908593801239589154190085462320437890625) (532112764909772780173174324368410733096398645545399825958005310546552861660464960047944748863041) := rfl
  have hBridge2 : q11EdgeS002G021082P04LogP3 = N3.frac (29063953780951032818137676686299384620119859435069073159372275640625) (623021103987455910297582326802354456013314062536525841900542676362520881) := rfl
  have hBridge3 : q11EdgeS002G021082P04LogY = N3.frac (-175344621545) (924167006231) := rfl
  have hInt4 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175344621545 : Int) * (-175344621545 : Int) * (854084655405969192825361 : Int) = (30745736304759278187025 : Int) * 924167006231 * 924167006231 := rfl
  have hBridge8 : (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) = N3.frac (30745736304759278187025) (854084655405969192825361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P04LogY ^ 2) = (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) := pow_two q11EdgeS002G021082P04LogY
  have hBridge10 : (q11EdgeS002G021082P04LogY ^ 2) = N3.frac (30745736304759278187025) (854084655405969192825361) := hBridge9.trans hBridge8
  have hInt11 : (623021103987455910297582326802354456013314062536525841900542676362520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (532112764909772780173174324368410733096398645545399825958005310546552861660464960047944748863041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29063953780951032818137676686299384620119859435069073159372275640625 : Int) * (30745736304759278187025 : Int) * (532112764909772780173174324368410733096398645545399825958005310546552861660464960047944748863041 : Int) = (893592658922831859497489889942626260818897417474917908593801239589154190085462320437890625 : Int) * 623021103987455910297582326802354456013314062536525841900542676362520881 * 854084655405969192825361 := rfl
  have hBridge15 : (q11EdgeS002G021082P04LogP3 * (q11EdgeS002G021082P04LogY ^ 2)) = N3.frac (893592658922831859497489889942626260818897417474917908593801239589154190085462320437890625) (532112764909772780173174324368410733096398645545399825958005310546552861660464960047944748863041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (532112764909772780173174324368410733096398645545399825958005310546552861660464960047944748863041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (532112764909772780173174324368410733096398645545399825958005310546552861660464960047944748863041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (893592658922831859497489889942626260818897417474917908593801239589154190085462320437890625 : Int) * 532112764909772780173174324368410733096398645545399825958005310546552861660464960047944748863041 = (893592658922831859497489889942626260818897417474917908593801239589154190085462320437890625 : Int) * 532112764909772780173174324368410733096398645545399825958005310546552861660464960047944748863041 := rfl
  have hBridge19 : (q11EdgeS002G021082P04LogP3 * (q11EdgeS002G021082P04LogY ^ 2)) = q11EdgeS002G021082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P04LogY ^ 2) 3 q11EdgeS002G021082P04LogP3 q11EdgeS002G021082P04LogP4 q11EdgeS002G021082P04LogP3_exact hBridge19
theorem q11EdgeS002G021082P04LogP5_exact : (q11EdgeS002G021082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G021082P04LogP5 := by
  have hBridge1 : q11EdgeS002G021082P04LogP5 = N3.frac (27474164255110086451045579069740132355537251146292154774671998584444266099112766377412607026714781197865244140625) (454469347455080780745087965312244346030435668097418564511540059293429249897359307293737828919671445582558399299220382801) := rfl
  have hBridge2 : q11EdgeS002G021082P04LogP4 = N3.frac (893592658922831859497489889942626260818897417474917908593801239589154190085462320437890625) (532112764909772780173174324368410733096398645545399825958005310546552861660464960047944748863041) := rfl
  have hBridge3 : q11EdgeS002G021082P04LogY = N3.frac (-175344621545) (924167006231) := rfl
  have hInt4 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175344621545 : Int) * (-175344621545 : Int) * (854084655405969192825361 : Int) = (30745736304759278187025 : Int) * 924167006231 * 924167006231 := rfl
  have hBridge8 : (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) = N3.frac (30745736304759278187025) (854084655405969192825361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P04LogY ^ 2) = (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) := pow_two q11EdgeS002G021082P04LogY
  have hBridge10 : (q11EdgeS002G021082P04LogY ^ 2) = N3.frac (30745736304759278187025) (854084655405969192825361) := hBridge9.trans hBridge8
  have hInt11 : (532112764909772780173174324368410733096398645545399825958005310546552861660464960047944748863041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (454469347455080780745087965312244346030435668097418564511540059293429249897359307293737828919671445582558399299220382801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (893592658922831859497489889942626260818897417474917908593801239589154190085462320437890625 : Int) * (30745736304759278187025 : Int) * (454469347455080780745087965312244346030435668097418564511540059293429249897359307293737828919671445582558399299220382801 : Int) = (27474164255110086451045579069740132355537251146292154774671998584444266099112766377412607026714781197865244140625 : Int) * 532112764909772780173174324368410733096398645545399825958005310546552861660464960047944748863041 * 854084655405969192825361 := rfl
  have hBridge15 : (q11EdgeS002G021082P04LogP4 * (q11EdgeS002G021082P04LogY ^ 2)) = N3.frac (27474164255110086451045579069740132355537251146292154774671998584444266099112766377412607026714781197865244140625) (454469347455080780745087965312244346030435668097418564511540059293429249897359307293737828919671445582558399299220382801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (454469347455080780745087965312244346030435668097418564511540059293429249897359307293737828919671445582558399299220382801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (454469347455080780745087965312244346030435668097418564511540059293429249897359307293737828919671445582558399299220382801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27474164255110086451045579069740132355537251146292154774671998584444266099112766377412607026714781197865244140625 : Int) * 454469347455080780745087965312244346030435668097418564511540059293429249897359307293737828919671445582558399299220382801 = (27474164255110086451045579069740132355537251146292154774671998584444266099112766377412607026714781197865244140625 : Int) * 454469347455080780745087965312244346030435668097418564511540059293429249897359307293737828919671445582558399299220382801 := rfl
  have hBridge19 : (q11EdgeS002G021082P04LogP4 * (q11EdgeS002G021082P04LogY ^ 2)) = q11EdgeS002G021082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P04LogY ^ 2) 4 q11EdgeS002G021082P04LogP4 q11EdgeS002G021082P04LogP5 q11EdgeS002G021082P04LogP4_exact hBridge19
theorem q11EdgeS002G021082P04LogP6_exact : (q11EdgeS002G021082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G021082P04LogP6 := by
  have hBridge1 : q11EdgeS002G021082P04LogP6 = N3.frac (844713409381257836140137625195552638901120271725716184816228616898278334342358052130776367664624367302244818883922024121352754150390625) (388155296013748350770006773737045627078387680089301922330949540437411341036289687749492157313559437607350662366419029067343866694656501161016161) := rfl
  have hBridge2 : q11EdgeS002G021082P04LogP5 = N3.frac (27474164255110086451045579069740132355537251146292154774671998584444266099112766377412607026714781197865244140625) (454469347455080780745087965312244346030435668097418564511540059293429249897359307293737828919671445582558399299220382801) := rfl
  have hBridge3 : q11EdgeS002G021082P04LogY = N3.frac (-175344621545) (924167006231) := rfl
  have hInt4 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175344621545 : Int) * (-175344621545 : Int) * (854084655405969192825361 : Int) = (30745736304759278187025 : Int) * 924167006231 * 924167006231 := rfl
  have hBridge8 : (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) = N3.frac (30745736304759278187025) (854084655405969192825361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P04LogY ^ 2) = (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) := pow_two q11EdgeS002G021082P04LogY
  have hBridge10 : (q11EdgeS002G021082P04LogY ^ 2) = N3.frac (30745736304759278187025) (854084655405969192825361) := hBridge9.trans hBridge8
  have hInt11 : (454469347455080780745087965312244346030435668097418564511540059293429249897359307293737828919671445582558399299220382801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (388155296013748350770006773737045627078387680089301922330949540437411341036289687749492157313559437607350662366419029067343866694656501161016161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27474164255110086451045579069740132355537251146292154774671998584444266099112766377412607026714781197865244140625 : Int) * (30745736304759278187025 : Int) * (388155296013748350770006773737045627078387680089301922330949540437411341036289687749492157313559437607350662366419029067343866694656501161016161 : Int) = (844713409381257836140137625195552638901120271725716184816228616898278334342358052130776367664624367302244818883922024121352754150390625 : Int) * 454469347455080780745087965312244346030435668097418564511540059293429249897359307293737828919671445582558399299220382801 * 854084655405969192825361 := rfl
  have hBridge15 : (q11EdgeS002G021082P04LogP5 * (q11EdgeS002G021082P04LogY ^ 2)) = N3.frac (844713409381257836140137625195552638901120271725716184816228616898278334342358052130776367664624367302244818883922024121352754150390625) (388155296013748350770006773737045627078387680089301922330949540437411341036289687749492157313559437607350662366419029067343866694656501161016161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (388155296013748350770006773737045627078387680089301922330949540437411341036289687749492157313559437607350662366419029067343866694656501161016161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (388155296013748350770006773737045627078387680089301922330949540437411341036289687749492157313559437607350662366419029067343866694656501161016161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (844713409381257836140137625195552638901120271725716184816228616898278334342358052130776367664624367302244818883922024121352754150390625 : Int) * 388155296013748350770006773737045627078387680089301922330949540437411341036289687749492157313559437607350662366419029067343866694656501161016161 = (844713409381257836140137625195552638901120271725716184816228616898278334342358052130776367664624367302244818883922024121352754150390625 : Int) * 388155296013748350770006773737045627078387680089301922330949540437411341036289687749492157313559437607350662366419029067343866694656501161016161 := rfl
  have hBridge19 : (q11EdgeS002G021082P04LogP5 * (q11EdgeS002G021082P04LogY ^ 2)) = q11EdgeS002G021082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P04LogY ^ 2) 5 q11EdgeS002G021082P04LogP5 q11EdgeS002G021082P04LogP6 q11EdgeS002G021082P04LogP5_exact hBridge19
def q11EdgeS002G021082P04LogPositive : QI := ⟨((550951419353 : Rat) / 549755813888), ((1101902840593 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G021082P04LogPositive_exact : logPos q11EdgeS002G021082P04LogArgument q11EdgeS002G021082P04LogK = q11EdgeS002G021082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G021082P04LogArgument q11EdgeS002G021082P04LogK q11EdgeS002G021082P04LogDown q11EdgeS002G021082P04LogUp q11EdgeS002G021082P04LogY q11EdgeS002G021082P04LogH0 q11EdgeS002G021082P04LogP6 q11EdgeS002G021082P04LogPositive
    q11EdgeS002G021082P04LogDown_exact q11EdgeS002G021082P04LogUp_exact q11EdgeS002G021082P04LogY_exact q11EdgeS002G021082P04LogH0_exact q11EdgeS002G021082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P04LogDown = N3.frac (374411192343) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G021082P04LogUp = N3.frac (748822384687) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G021082P04LogY = N3.frac (-175344621545) (924167006231) := rfl
  have hBridge7 : q11EdgeS002G021082P04LogH0 = N3.frac (45544321494631829995157858696119220995744219128576821950464385839398147183390793416412353467002742454669438353542794065124) (44992465398052997293763708565912190257013131141644437886642465870049495739838571422080045063047473112673281530622817897299) := rfl
  have hBridge8 : q11EdgeS002G021082P04LogP6 = N3.frac (844713409381257836140137625195552638901120271725716184816228616898278334342358052130776367664624367302244818883922024121352754150390625) (388155296013748350770006773737045627078387680089301922330949540437411341036289687749492157313559437607350662366419029067343866694656501161016161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (374411192343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374411192342 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G021082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (924167006231 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 924167006230 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-175344621545 : Int) * 1 < (0 : Int) * 924167006231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175344621544 rfl
  have hBridge16 : q11EdgeS002G021082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G021082P04LogY) = N3.frac (175344621545) (924167006231) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-175344621545) (924167006231))
  have hInt18 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (44992465398052997293763708565912190257013131141644437886642465870049495739838571422080045063047473112673281530622817897299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41580552049870496245253951391675039207451911859228935371971200227395237165677800990363587536762154871968733537378314965003903251070069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-175344621545 : Int) * (45544321494631829995157858696119220995744219128576821950464385839398147183390793416412353467002742454669438353542794065124 : Int) * (41580552049870496245253951391675039207451911859228935371971200227395237165677800990363587536762154871968733537378314965003903251070069 : Int) = (-7985951816000026979611733915603611965698988158721852539363026472010125268445866381438101710334364521191116986179669135311039863496580 : Int) * 924167006231 * 44992465398052997293763708565912190257013131141644437886642465870049495739838571422080045063047473112673281530622817897299 := rfl
  have hBridge22 : (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogH0) = N3.frac (-7985951816000026979611733915603611965698988158721852539363026472010125268445866381438101710334364521191116986179669135311039863496580) (41580552049870496245253951391675039207451911859228935371971200227395237165677800990363587536762154871968733537378314965003903251070069) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41580552049870496245253951391675039207451911859228935371971200227395237165677800990363587536762154871968733537378314965003903251070069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41580552049870496245253951391675039207451911859228935371971200227395237165677800990363587536762154871968733537378314965003903251070069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7985951816000026979611733915603611965698988158721852539363026472010125268445866381438101710334364521191116986179669135311039863496580 : Int) * (41580552049870496245253951391675039207451911859228935371971200227395237165677800990363587536762154871968733537378314965003903251070069 : Int) = (-15971903632000053959223467831207223931397976317443705078726052944020250536891732762876203420668729042382233972359338270622079726993160 : Int) * 1 * 41580552049870496245253951391675039207451911859228935371971200227395237165677800990363587536762154871968733537378314965003903251070069 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogH0)) = N3.frac (-15971903632000053959223467831207223931397976317443705078726052944020250536891732762876203420668729042382233972359338270622079726993160) (41580552049870496245253951391675039207451911859228935371971200227395237165677800990363587536762154871968733537378314965003903251070069) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (388155296013748350770006773737045627078387680089301922330949540437411341036289687749492157313559437607350662366419029067343866694656501161016161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (358720317869733421547730823712156453195683609470523524291266921981567713276994797855505962915085916996061295318588352041236949370220248082877481197178699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175344621545 : Int) * (844713409381257836140137625195552638901120271725716184816228616898278334342358052130776367664624367302244818883922024121352754150390625 : Int) * (358720317869733421547730823712156453195683609470523524291266921981567713276994797855505962915085916996061295318588352041236949370220248082877481197178699191 : Int) = (148115953081943307894058055474129234085242978722273268470682882204227406297333749113754363035183335169197190396138376604848959829943672154541015625 : Int) * 924167006231 * 388155296013748350770006773737045627078387680089301922330949540437411341036289687749492157313559437607350662366419029067343866694656501161016161 := rfl
  have hBridge32 : ((-q11EdgeS002G021082P04LogY) * q11EdgeS002G021082P04LogP6) = N3.frac (148115953081943307894058055474129234085242978722273268470682882204227406297333749113754363035183335169197190396138376604848959829943672154541015625) (358720317869733421547730823712156453195683609470523524291266921981567713276994797855505962915085916996061295318588352041236949370220248082877481197178699191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (924167006231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-175344621545 : Int) * (-175344621545 : Int) * (854084655405969192825361 : Int) = (30745736304759278187025 : Int) * 924167006231 * 924167006231 := rfl
  have hBridge37 : (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) = N3.frac (30745736304759278187025) (854084655405969192825361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G021082P04LogY ^ 2) = (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogY) := pow_two q11EdgeS002G021082P04LogY
  have hBridge39 : (q11EdgeS002G021082P04LogY ^ 2) = N3.frac (30745736304759278187025) (854084655405969192825361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 854084655405969192825361 - (30745736304759278187025 : Int) * 1) * (854084655405969192825361 : Int) = (823338919101209914638336 : Int) * 1 * 854084655405969192825361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G021082P04LogY ^ 2)) = N3.frac (823338919101209914638336) (854084655405969192825361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (358720317869733421547730823712156453195683609470523524291266921981567713276994797855505962915085916996061295318588352041236949370220248082877481197178699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (854084655405969192825361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (345806937175474470627709364936625058586546577821716624329452476345835087159917626622277835159732764128375969892700518804927727958641397201224895728678076416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (823338919101209914638336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (148115953081943307894058055474129234085242978722273268470682882204227406297333749113754363035183335169197190396138376604848959829943672154541015625 : Int) * 854084655405969192825361 * (345806937175474470627709364936625058586546577821716624329452476345835087159917626622277835159732764128375969892700518804927727958641397201224895728678076416 : Int) = (148115953081943307894058055474129234085242978722273268470682882204227406297333749113754363035183335169197190396138376604848959829943672154541015625 : Int) * 358720317869733421547730823712156453195683609470523524291266921981567713276994797855505962915085916996061295318588352041236949370220248082877481197178699191 * (823338919101209914638336 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G021082P04LogY) * q11EdgeS002G021082P04LogP6) / ((1 : Rat) - (q11EdgeS002G021082P04LogY ^ 2))) = N3.frac (148115953081943307894058055474129234085242978722273268470682882204227406297333749113754363035183335169197190396138376604848959829943672154541015625) (345806937175474470627709364936625058586546577821716624329452476345835087159917626622277835159732764128375969892700518804927727958641397201224895728678076416) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (345806937175474470627709364936625058586546577821716624329452476345835087159917626622277835159732764128375969892700518804927727958641397201224895728678076416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (172903468587737235313854682468312529293273288910858312164726238172917543579958813311138917579866382064187984946350259402463863979320698600612447864339038208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (148115953081943307894058055474129234085242978722273268470682882204227406297333749113754363035183335169197190396138376604848959829943672154541015625 : Int) * (172903468587737235313854682468312529293273288910858312164726238172917543579958813311138917579866382064187984946350259402463863979320698600612447864339038208 : Int) = (148115953081943307894058055474129234085242978722273268470682882204227406297333749113754363035183335169197190396138376604848959829943672154541015625 : Int) * 1 * 345806937175474470627709364936625058586546577821716624329452476345835087159917626622277835159732764128375969892700518804927727958641397201224895728678076416 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G021082P04LogY) * q11EdgeS002G021082P04LogP6) / ((1 : Rat) - (q11EdgeS002G021082P04LogY ^ 2)))) = N3.frac (148115953081943307894058055474129234085242978722273268470682882204227406297333749113754363035183335169197190396138376604848959829943672154541015625) (172903468587737235313854682468312529293273288910858312164726238172917543579958813311138917579866382064187984946350259402463863979320698600612447864339038208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G021082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G021082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G021082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G021082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((748822384687 : Int) * 549755813888 - (374411192343 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G021082P04LogUp - q11EdgeS002G021082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (748822384686 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (374411192343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (748822384686 : Int) = (1 : Int) * 1099511627776 * (374411192343 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G021082P04LogUp - q11EdgeS002G021082P04LogDown) / q11EdgeS002G021082P04LogDown) = N3.frac (1) (748822384686) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (41580552049870496245253951391675039207451911859228935371971200227395237165677800990363587536762154871968733537378314965003903251070069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (172903468587737235313854682468312529293273288910858312164726238172917543579958813311138917579866382064187984946350259402463863979320698600612447864339038208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5705814463395328765357204521454313466678018534058324301435965859706278938138640839267584280135590608118203503229558560281307511317583053820210779523188260864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15971903632000053959223467831207223931397976317443705078726052944020250536891732762876203420668729042382233972359338270622079726993160 : Int) * 172903468587737235313854682468312529293273288910858312164726238172917543579958813311138917579866382064187984946350259402463863979320698600612447864339038208 - (148115953081943307894058055474129234085242978722273268470682882204227406297333749113754363035183335169197190396138376604848959829943672154541015625 : Int) * 41580552049870496245253951391675039207451911859228935371971200227395237165677800990363587536762154871968733537378314965003903251070069) * (5705814463395328765357204521454313466678018534058324301435965859706278938138640839267584280135590608118203503229558560281307511317583053820210779523188260864 : Int) = (-2191714983614428658026658205440946388439808256774472724703099697782097206791340903844472621113310262266821023785543204532197309360166248518137362232877812585 : Int) * 41580552049870496245253951391675039207451911859228935371971200227395237165677800990363587536762154871968733537378314965003903251070069 * 172903468587737235313854682468312529293273288910858312164726238172917543579958813311138917579866382064187984946350259402463863979320698600612447864339038208 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082P04LogY) * q11EdgeS002G021082P04LogP6) / ((1 : Rat) - (q11EdgeS002G021082P04LogY ^ 2))))) = N3.frac (-2191714983614428658026658205440946388439808256774472724703099697782097206791340903844472621113310262266821023785543204532197309360166248518137362232877812585) (5705814463395328765357204521454313466678018534058324301435965859706278938138640839267584280135590608118203503229558560281307511317583053820210779523188260864) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G021082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5705814463395328765357204521454313466678018534058324301435965859706278938138640839267584280135590608118203503229558560281307511317583053820210779523188260864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2720744353959717161825754414298207028712281481770670080869658403256549328870125217088501110141558937129117728819636612072614436777869727048974408876032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2191714983614428658026658205440946388439808256774472724703099697782097206791340903844472621113310262266821023785543204532197309360166248518137362232877812585 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 5705814463395328765357204521454313466678018534058324301435965859706278938138640839267584280135590608118203503229558560281307511317583053820210779523188260864) * (2720744353959717161825754414298207028712281481770670080869658403256549328870125217088501110141558937129117728819636612072614436777869727048974408876032000000000000000000000 : Int) = (2726661411565222811745443429869856033649325709735258188133248320610739280313495318987535901469401893536430208982185801662252598113589701555489463939299078142887479759058563 : Int) * 5705814463395328765357204521454313466678018534058324301435965859706278938138640839267584280135590608118203503229558560281307511317583053820210779523188260864 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082P04LogY) * q11EdgeS002G021082P04LogP6) / ((1 : Rat) - (q11EdgeS002G021082P04LogY ^ 2))))) + ((q11EdgeS002G021082P04LogK : Rat) * L2.lo)) = N3.frac (2726661411565222811745443429869856033649325709735258188133248320610739280313495318987535901469401893536430208982185801662252598113589701555489463939299078142887479759058563) (2720744353959717161825754414298207028712281481770670080869658403256549328870125217088501110141558937129117728819636612072614436777869727048974408876032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (41580552049870496245253951391675039207451911859228935371971200227395237165677800990363587536762154871968733537378314965003903251070069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (172903468587737235313854682468312529293273288910858312164726238172917543579958813311138917579866382064187984946350259402463863979320698600612447864339038208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5705814463395328765357204521454313466678018534058324301435965859706278938138640839267584280135590608118203503229558560281307511317583053820210779523188260864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15971903632000053959223467831207223931397976317443705078726052944020250536891732762876203420668729042382233972359338270622079726993160 : Int) * 172903468587737235313854682468312529293273288910858312164726238172917543579958813311138917579866382064187984946350259402463863979320698600612447864339038208 + (148115953081943307894058055474129234085242978722273268470682882204227406297333749113754363035183335169197190396138376604848959829943672154541015625 : Int) * 41580552049870496245253951391675039207451911859228935371971200227395237165677800990363587536762154871968733537378314965003903251070069) * (5705814463395328765357204521454313466678018534058324301435965859706278938138640839267584280135590608118203503229558560281307511317583053820210779523188260864 : Int) = (-2191714973838775754618399884433114727147278807148436129033063978717026981312332088220445179605522301944720902618528638387064453440134899741855000033170781335 : Int) * 41580552049870496245253951391675039207451911859228935371971200227395237165677800990363587536762154871968733537378314965003903251070069 * 172903468587737235313854682468312529293273288910858312164726238172917543579958813311138917579866382064187984946350259402463863979320698600612447864339038208 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P04LogY) * q11EdgeS002G021082P04LogP6) / ((1 : Rat) - (q11EdgeS002G021082P04LogY ^ 2))))) = N3.frac (-2191714973838775754618399884433114727147278807148436129033063978717026981312332088220445179605522301944720902618528638387064453440134899741855000033170781335) (5705814463395328765357204521454313466678018534058324301435965859706278938138640839267584280135590608118203503229558560281307511317583053820210779523188260864) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5705814463395328765357204521454313466678018534058324301435965859706278938138640839267584280135590608118203503229558560281307511317583053820210779523188260864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748822384686 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5705814463395328765357204521454313466678018534058324301435965859706278938138640839267584280135590608118203503229558560281307511317583053820210779523188260864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2191714973838775754618399884433114727147278807148436129033063978717026981312332088220445179605522301944720902618528638387064453440134899741855000033170781335 : Int) * 748822384686 + (1 : Int) * 5705814463395328765357204521454313466678018534058324301435965859706278938138640839267584280135590608118203503229558560281307511317583053820210779523188260864) * (5705814463395328765357204521454313466678018534058324301435965859706278938138640839267584280135590608118203503229558560281307511317583053820210779523188260864 : Int) = (-2191714973831156037873703583957012049112419373332733783606799964500514388244362795126354517677978493107616832094556679872821114502352322718892055036500341911 : Int) * 5705814463395328765357204521454313466678018534058324301435965859706278938138640839267584280135590608118203503229558560281307511317583053820210779523188260864 * 748822384686 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P04LogY) * q11EdgeS002G021082P04LogP6) / ((1 : Rat) - (q11EdgeS002G021082P04LogY ^ 2))))) + ((q11EdgeS002G021082P04LogUp - q11EdgeS002G021082P04LogDown) / q11EdgeS002G021082P04LogDown)) = N3.frac (-2191714973831156037873703583957012049112419373332733783606799964500514388244362795126354517677978493107616832094556679872821114502352322718892055036500341911) (5705814463395328765357204521454313466678018534058324301435965859706278938138640839267584280135590608118203503229558560281307511317583053820210779523188260864) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G021082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5705814463395328765357204521454313466678018534058324301435965859706278938138640839267584280135590608118203503229558560281307511317583053820210779523188260864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2720744353959717161825754414298207028712281481770670080869658403256549328870125217088501110141558937129117728819636612072614436777869727048974408876032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2191714973831156037873703583957012049112419373332733783606799964500514388244362795126354517677978493107616832094556679872821114502352322718892055036500341911 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5705814463395328765357204521454313466678018534058324301435965859706278938138640839267584280135590608118203503229558560281307511317583053820210779523188260864) * (2720744353959717161825754414298207028712281481770670080869658403256549328870125217088501110141558937129117728819636612072614436777869727048974408876032000000000000000000000 : Int) = (2726661416230250725871060576557709368485381127980882524390065075118614468735626876660766388010963521323895953120549499608616334201518970831063157319184101632668106799466877 : Int) * 5705814463395328765357204521454313466678018534058324301435965859706278938138640839267584280135590608118203503229558560281307511317583053820210779523188260864 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P04LogY) * q11EdgeS002G021082P04LogP6) / ((1 : Rat) - (q11EdgeS002G021082P04LogY ^ 2))))) + ((q11EdgeS002G021082P04LogUp - q11EdgeS002G021082P04LogDown) / q11EdgeS002G021082P04LogDown)) + ((q11EdgeS002G021082P04LogK : Rat) * L2.hi)) = N3.frac (2726661416230250725871060576557709368485381127980882524390065075118614468735626876660766388010963521323895953120549499608616334201518970831063157319184101632668106799466877) (2720744353959717161825754414298207028712281481770670080869658403256549328870125217088501110141558937129117728819636612072614436777869727048974408876032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2720744353959717161825754414298207028712281481770670080869658403256549328870125217088501110141558937129117728819636612072614436777869727048974408876032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1101902838706 : Int) * 2720744353959717161825754414298207028712281481770670080869658403256549328870125217088501110141558937129117728819636612072614436777869727048974408876032000000000000000000000 ≤ (2726661411565222811745443429869856033649325709735258188133248320610739280313495318987535901469401893536430208982185801662252598113589701555489463939299078142887479759058563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2549613545695750471925187648400528187002867051961128048213296296123853452648085584245467892598024798593877453956482638186139509139966257868399020087843986692732885441445888 rfl
  have hInt115 : (2726661411565222811745443429869856033649325709735258188133248320610739280313495318987535901469401893536430208982185801662252598113589701555489463939299078142887479759058563 : Int) * 1099511627776 < ((1101902838706 : Int)+1) * 2720744353959717161825754414298207028712281481770670080869658403256549328870125217088501110141558937129117728819636612072614436777869727048974408876032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171130808263966689900566765897678841709414429809542032656362107132695876222039632843033217543534138535240274863153973886474927637903469180575388788188013307267114558554111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082P04LogY) * q11EdgeS002G021082P04LogP6) / ((1 : Rat) - (q11EdgeS002G021082P04LogY ^ 2))))) + ((q11EdgeS002G021082P04LogK : Rat) * L2.lo))) = N3.frac (1101902838706) 1099511627776 := root129_rdn_cert (1101902838706 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2720744353959717161825754414298207028712281481770670080869658403256549328870125217088501110141558937129117728819636612072614436777869727048974408876032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1101902840593 : Int)-1) * 2720744353959717161825754414298207028712281481770670080869658403256549328870125217088501110141558937129117728819636612072614436777869727048974408876032000000000000000000000 < (2726661416230250725871060576557709368485381127980882524390065075118614468735626876660766388010963521323895953120549499608616334201518970831063157319184101632668106799466877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 478197458404435963890549434723331045830896579609520053140781987332397204504001513073260211234563080489240998235012075451296872417916967864361192864185325042039539265175551 rfl
  have hInt119 : (2726661416230250725871060576557709368485381127980882524390065075118614468735626876660766388010963521323895953120549499608616334201518970831063157319184101632668106799466877 : Int) * 1099511627776 ≤ (1101902840593 : Int) * 2720744353959717161825754414298207028712281481770670080869658403256549328870125217088501110141558937129117728819636612072614436777869727048974408876032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2242546895555281197935204979574875982881384902161150027728876415924152124366123704015240898906995856639876730584624536621317564359952759184613216011846674957960460734824448 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P04LogY) * q11EdgeS002G021082P04LogP6) / ((1 : Rat) - (q11EdgeS002G021082P04LogY ^ 2))))) + ((q11EdgeS002G021082P04LogUp - q11EdgeS002G021082P04LogDown) / q11EdgeS002G021082P04LogDown)) + ((q11EdgeS002G021082P04LogK : Rat) * L2.hi))) = N3.frac (1101902840593) 1099511627776 := root129_rup_cert (1101902840593 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G021082P04LogPositive.lo = N3.frac (550951419353) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G021082P04LogPositive.hi = N3.frac (1101902840593) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1101902838706 : Int) * 549755813888 = (550951419353 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082P04LogY) * q11EdgeS002G021082P04LogP6) / ((1 : Rat) - (q11EdgeS002G021082P04LogY ^ 2))))) + ((q11EdgeS002G021082P04LogK : Rat) * L2.lo))) = q11EdgeS002G021082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1101902840593 : Int) * 1099511627776 = (1101902840593 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G021082P04LogY * q11EdgeS002G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P04LogY) * q11EdgeS002G021082P04LogP6) / ((1 : Rat) - (q11EdgeS002G021082P04LogY ^ 2))))) + ((q11EdgeS002G021082P04LogUp - q11EdgeS002G021082P04LogDown) / q11EdgeS002G021082P04LogDown)) + ((q11EdgeS002G021082P04LogK : Rat) * L2.hi))) = q11EdgeS002G021082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G021082P04LogValue : QI := ⟨((550951419353 : Rat) / 549755813888), ((1101902840593 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G021082P04LogValue_exact : logI q11EdgeS002G021082P04LogArgument = q11EdgeS002G021082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G021082P04LogArgument q11EdgeS002G021082P04LogK q11EdgeS002G021082P04LogPositive q11EdgeS002G021082P04LogValue q11EdgeS002G021082P04LogK_exact q11EdgeS002G021082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P04LogArgument = N3.frac (68936375121376341990825423810098074322449241) (25305181700208447147234873291750756025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25305181700208447147234873291750756025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25305181700208447147234873291750756024999999 rfl
  have hInt7 : (0 : Int) * 25305181700208447147234873291750756025000000 < (68936375121376341990825423810098074322449241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68936375121376341990825423810098074322449240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G021082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082P04LogPositive.lo = N3.frac (550951419353) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G021082P04LogPositive.hi = N3.frac (1101902840593) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G021082P04LogValue.lo = N3.frac (550951419353) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G021082P04LogValue.hi = N3.frac (1101902840593) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (550951419353 : Int) * 549755813888 = (550951419353 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G021082P04LogPositive.lo = q11EdgeS002G021082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1101902840593 : Int) * 1099511627776 = (1101902840593 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G021082P04LogPositive.hi = q11EdgeS002G021082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G021082P04AtanMagnitude : Rat := ((8254610876394544510171 : Rat) / 893182176650000000000)
def q11EdgeS002G021082P04AtanReduced : Rat := ((893182176650000000000 : Rat) / 8254610876394544510171)
def q11EdgeS002G021082P04AtanRatio : Rat := ((893182176650000000000 : Rat) / 8254610876394544510171)
def q11EdgeS002G021082P04AtanDown : Rat := ((118971590987 : Rat) / 1099511627776)
def q11EdgeS002G021082P04AtanUp : Rat := ((29742897747 : Rat) / 274877906944)
def q11EdgeS002G021082P04AtanIndex : Nat := 0
theorem q11EdgeS002G021082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G021082P04AtanArgument = q11EdgeS002G021082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G021082P04AtanArgument = N3.frac (8254610876394544510171) (893182176650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (0 : Int) * 893182176650000000000 ≤ (8254610876394544510171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8254610876394544510171 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G021082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G021082P04AtanMagnitude = N3.frac (8254610876394544510171) (893182176650000000000) := rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8254610876394544510171 : Int) * 893182176650000000000 = (8254610876394544510171 : Int) * 893182176650000000000 := rfl
  have hBridge11 : q11EdgeS002G021082P04AtanArgument = q11EdgeS002G021082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G021082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G021082P04AtanMagnitude = q11EdgeS002G021082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G021082P04AtanMagnitude = N3.frac (8254610876394544510171) (893182176650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (1 : Int) * 893182176650000000000 < (8254610876394544510171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7361428699744544510170 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G021082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8254610876394544510171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8254610876394544510171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 893182176650000000000 * (8254610876394544510171 : Int) = (893182176650000000000 : Int) * 1 * (8254610876394544510171 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G021082P04AtanMagnitude) = N3.frac (893182176650000000000) (8254610876394544510171) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G021082P04AtanReduced = N3.frac (893182176650000000000) (8254610876394544510171) := rfl
  have hInt14 : (8254610876394544510171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8254610876394544510171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (893182176650000000000 : Int) * 8254610876394544510171 = (893182176650000000000 : Int) * 8254610876394544510171 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G021082P04AtanMagnitude) = q11EdgeS002G021082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G021082P04AtanIndex_exact : atIdx q11EdgeS002G021082P04AtanReduced = q11EdgeS002G021082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G021082P04AtanReduced = N3.frac (893182176650000000000) (8254610876394544510171) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8254610876394544510171 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8254610876394544510170 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (893182176650000000000 : Int) * 8 < (1 : Int) * 8254610876394544510171 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1109153463194544510170 rfl
  have hBridge13 : q11EdgeS002G021082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G021082P04AtanIndex]
theorem q11EdgeS002G021082P04AtanRatio_exact : (q11EdgeS002G021082P04AtanReduced - (q11EdgeS002G021082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G021082P04AtanReduced * ((q11EdgeS002G021082P04AtanIndex : Rat) / 4)) = q11EdgeS002G021082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G021082P04AtanReduced = N3.frac (893182176650000000000) (8254610876394544510171) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G021082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G021082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G021082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G021082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8254610876394544510171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8254610876394544510171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((893182176650000000000 : Int) * 1 - (0 : Int) * 8254610876394544510171) * (8254610876394544510171 : Int) = (893182176650000000000 : Int) * 8254610876394544510171 * 1 := rfl
  have hBridge16 : (q11EdgeS002G021082P04AtanReduced - ((q11EdgeS002G021082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (893182176650000000000) (8254610876394544510171) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8254610876394544510171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (893182176650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8254610876394544510171 * 1 := rfl
  have hBridge22 : (q11EdgeS002G021082P04AtanReduced * ((q11EdgeS002G021082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G021082P04AtanReduced * ((q11EdgeS002G021082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8254610876394544510171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8254610876394544510171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (893182176650000000000 : Int) * 1 * (8254610876394544510171 : Int) = (893182176650000000000 : Int) * 8254610876394544510171 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082P04AtanReduced - ((q11EdgeS002G021082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082P04AtanReduced * ((q11EdgeS002G021082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (893182176650000000000) (8254610876394544510171) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G021082P04AtanRatio = N3.frac (893182176650000000000) (8254610876394544510171) := rfl
  have hInt35 : (8254610876394544510171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8254610876394544510171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (893182176650000000000 : Int) * 8254610876394544510171 = (893182176650000000000 : Int) * 8254610876394544510171 := rfl
  have hBridge38 : ((q11EdgeS002G021082P04AtanReduced - ((q11EdgeS002G021082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082P04AtanReduced * ((q11EdgeS002G021082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G021082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G021082P04AtanDown_exact : rdn q11EdgeS002G021082P04AtanRatio = q11EdgeS002G021082P04AtanDown := by
  have hBridge1 : q11EdgeS002G021082P04AtanRatio = N3.frac (893182176650000000000) (8254610876394544510171) := rfl
  have hInt2 : 0 < (8254610876394544510171 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (118971590987 : Int) * 8254610876394544510171 ≤ (893182176650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5698915928169526571223 rfl
  have hInt4 : (893182176650000000000 : Int) * 1099511627776 < ((118971590987 : Int)+1) * 8254610876394544510171 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2555694948225017938947 rfl
  have hBridge5 : (rdn q11EdgeS002G021082P04AtanRatio) = N3.frac (118971590987) 1099511627776 := root129_rdn_cert (118971590987 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082P04AtanDown = N3.frac (118971590987) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118971590987 : Int) * 1099511627776 = (118971590987 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G021082P04AtanRatio) = q11EdgeS002G021082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G021082P04AtanUp_exact : rup q11EdgeS002G021082P04AtanRatio = q11EdgeS002G021082P04AtanUp := by
  have hBridge1 : q11EdgeS002G021082P04AtanRatio = N3.frac (893182176650000000000) (8254610876394544510171) := rfl
  have hInt2 : 0 < (8254610876394544510171 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((118971590988 : Int)-1) * 8254610876394544510171 < (893182176650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5698915928169526571222 rfl
  have hInt4 : (893182176650000000000 : Int) * 1099511627776 ≤ (118971590988 : Int) * 8254610876394544510171 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2555694948225017938948 rfl
  have hBridge5 : (rup q11EdgeS002G021082P04AtanRatio) = N3.frac (118971590988) 1099511627776 := root129_rup_cert (118971590988 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082P04AtanUp = N3.frac (29742897747) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118971590988 : Int) * 274877906944 = (29742897747 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G021082P04AtanRatio) = q11EdgeS002G021082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G021082P04AtanH0 : Rat := ((8912819669817537394739252928480511489534531296957056493506405220309405596945049189555549234813633455105130907476060095218813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G021082P04AtanH1 : Rat := ((2449877850855220865975064024303638812188771506621227880380441011045231399673873875147583978603797083 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G021082P04AtanH2 : Rat := ((1214277579491255427553797683471534372425066533630393292934650585082174016013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G021082P04AtanH3 : Rat := ((143383703906148750993312666473154553566758598513679 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G021082P04AtanH4 : Rat := ((13170795860603118745060415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G021082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082P04AtanP1 : Rat := ((14154239461978019634169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G021082P04AtanP2 : Rat := ((200342494747015818721131809890638064592320561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G021082P04AtanP3 : Rat := ((2835695645059335406754847633366516742460161257898425168195996848809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G021082P04AtanP4 : Rat := ((40137115201458060918119508012051456446099244839323987947941905424404269783711454983354721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G021082P04AtanP5 : Rat := ((568110339874435537309718051692619745881269580703677815081470539371745175149139271781751548096720677216779061849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G021082P04AtanP6 : Rat := ((8041169791408480334061570723646739648985409515078945697885490236583330754379208968132523562371662968035982013501807614567058004718481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G021082P04AtanH6_exact : hsum (-q11EdgeS002G021082P04AtanDown ^ 2) 6 0 = q11EdgeS002G021082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G021082P04AtanDown = N3.frac (118971590987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118971590987 : Int) * (118971590987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14154239461978019634169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P04AtanDown ^ 2) = (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) := pow_two q11EdgeS002G021082P04AtanDown
  have hBridge8 : (q11EdgeS002G021082P04AtanDown ^ 2) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P04AtanDown ^ 2)) = N3.frac (-14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G021082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G021082P04AtanH5_exact : hsum (-q11EdgeS002G021082P04AtanDown ^ 2) 5 1 = q11EdgeS002G021082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G021082P04AtanDown = N3.frac (118971590987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118971590987 : Int) * (118971590987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14154239461978019634169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P04AtanDown ^ 2) = (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) := pow_two q11EdgeS002G021082P04AtanDown
  have hBridge8 : (q11EdgeS002G021082P04AtanDown ^ 2) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P04AtanDown ^ 2)) = N3.frac (-14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14154239461978019634169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P04AtanDown ^ 2)) * q11EdgeS002G021082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082P04AtanDown ^ 2)) * q11EdgeS002G021082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082P04AtanDown ^ 2)) * q11EdgeS002G021082P04AtanH6)) = q11EdgeS002G021082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P04AtanDown ^ 2) 5 0 q11EdgeS002G021082P04AtanH6 q11EdgeS002G021082P04AtanH5 q11EdgeS002G021082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_04c2825342047543 : q11EdgeS002G021082P04AtanH4 = N3.frac (13170795860603118745060415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G021082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P04AtanH4_exact : hsum (-q11EdgeS002G021082P04AtanDown ^ 2) 4 2 = q11EdgeS002G021082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G021082P04AtanDown = N3.frac (118971590987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118971590987 : Int) * (118971590987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14154239461978019634169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P04AtanDown ^ 2) = (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) := pow_two q11EdgeS002G021082P04AtanDown
  have hBridge8 : (q11EdgeS002G021082P04AtanDown ^ 2) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P04AtanDown ^ 2)) = N3.frac (-14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P04AtanH4 = N3.frac (13170795860603118745060415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_04c2825342047543
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14154239461978019634169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14154239461978019634169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P04AtanDown ^ 2)) * q11EdgeS002G021082P04AtanH5) = N3.frac (-14154239461978019634169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14154239461978019634169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13170795860603118745060415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082P04AtanDown ^ 2)) * q11EdgeS002G021082P04AtanH5)) = N3.frac (13170795860603118745060415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13170795860603118745060415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13170795860603118745060415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082P04AtanDown ^ 2)) * q11EdgeS002G021082P04AtanH5)) = q11EdgeS002G021082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P04AtanDown ^ 2) 4 1 q11EdgeS002G021082P04AtanH5 q11EdgeS002G021082P04AtanH4 q11EdgeS002G021082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_68f0046347d6358e : q11EdgeS002G021082P04AtanH3 = N3.frac (143383703906148750993312666473154553566758598513679) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G021082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P04AtanH3_exact : hsum (-q11EdgeS002G021082P04AtanDown ^ 2) 3 3 = q11EdgeS002G021082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G021082P04AtanDown = N3.frac (118971590987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118971590987 : Int) * (118971590987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14154239461978019634169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P04AtanDown ^ 2) = (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) := pow_two q11EdgeS002G021082P04AtanDown
  have hBridge8 : (q11EdgeS002G021082P04AtanDown ^ 2) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P04AtanDown ^ 2)) = N3.frac (-14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P04AtanH3 = N3.frac (143383703906148750993312666473154553566758598513679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_68f0046347d6358e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P04AtanH4 = N3.frac (13170795860603118745060415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_04c2825342047543
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14154239461978019634169 : Int) * (13170795860603118745060415 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-186422598515805415550304566536780768454103320135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P04AtanDown ^ 2)) * q11EdgeS002G021082P04AtanH4) = N3.frac (-186422598515805415550304566536780768454103320135) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-186422598515805415550304566536780768454103320135 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143383703906148750993312666473154553566758598513679 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082P04AtanDown ^ 2)) * q11EdgeS002G021082P04AtanH4)) = N3.frac (143383703906148750993312666473154553566758598513679) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143383703906148750993312666473154553566758598513679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143383703906148750993312666473154553566758598513679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082P04AtanDown ^ 2)) * q11EdgeS002G021082P04AtanH4)) = q11EdgeS002G021082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P04AtanDown ^ 2) 3 2 q11EdgeS002G021082P04AtanH4 q11EdgeS002G021082P04AtanH3 q11EdgeS002G021082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_62e567241f3dc841 : q11EdgeS002G021082P04AtanH2 = N3.frac (1214277579491255427553797683471534372425066533630393292934650585082174016013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G021082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P04AtanH2_exact : hsum (-q11EdgeS002G021082P04AtanDown ^ 2) 2 4 = q11EdgeS002G021082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G021082P04AtanDown = N3.frac (118971590987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118971590987 : Int) * (118971590987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14154239461978019634169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P04AtanDown ^ 2) = (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) := pow_two q11EdgeS002G021082P04AtanDown
  have hBridge8 : (q11EdgeS002G021082P04AtanDown ^ 2) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P04AtanDown ^ 2)) = N3.frac (-14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P04AtanH2 = N3.frac (1214277579491255427553797683471534372425066533630393292934650585082174016013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_62e567241f3dc841
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P04AtanH3 = N3.frac (143383703906148750993312666473154553566758598513679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_68f0046347d6358e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14154239461978019634169 : Int) * (143383703906148750993312666473154553566758598513679 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2029487280032982569485496908661631808675961380882129008724502482722297751 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P04AtanDown ^ 2)) * q11EdgeS002G021082P04AtanH3) = N3.frac (-2029487280032982569485496908661631808675961380882129008724502482722297751) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2029487280032982569485496908661631808675961380882129008724502482722297751 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214277579491255427553797683471534372425066533630393292934650585082174016013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082P04AtanDown ^ 2)) * q11EdgeS002G021082P04AtanH3)) = N3.frac (1214277579491255427553797683471534372425066533630393292934650585082174016013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214277579491255427553797683471534372425066533630393292934650585082174016013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214277579491255427553797683471534372425066533630393292934650585082174016013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082P04AtanDown ^ 2)) * q11EdgeS002G021082P04AtanH3)) = q11EdgeS002G021082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P04AtanDown ^ 2) 2 3 q11EdgeS002G021082P04AtanH3 q11EdgeS002G021082P04AtanH2 q11EdgeS002G021082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2290bb75da7a71a5 : q11EdgeS002G021082P04AtanH1 = N3.frac (2449877850855220865975064024303638812188771506621227880380441011045231399673873875147583978603797083) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G021082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P04AtanH1_exact : hsum (-q11EdgeS002G021082P04AtanDown ^ 2) 1 5 = q11EdgeS002G021082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G021082P04AtanDown = N3.frac (118971590987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118971590987 : Int) * (118971590987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14154239461978019634169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P04AtanDown ^ 2) = (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) := pow_two q11EdgeS002G021082P04AtanDown
  have hBridge8 : (q11EdgeS002G021082P04AtanDown ^ 2) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P04AtanDown ^ 2)) = N3.frac (-14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P04AtanH1 = N3.frac (2449877850855220865975064024303638812188771506621227880380441011045231399673873875147583978603797083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2290bb75da7a71a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P04AtanH2 = N3.frac (1214277579491255427553797683471534372425066533630393292934650585082174016013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_62e567241f3dc841
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14154239461978019634169 : Int) * (1214277579491255427553797683471534372425066533630393292934650585082174016013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-17187175633430279191186046322193880177352216700706068908392045989432383602765960128937231807948197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P04AtanDown ^ 2)) * q11EdgeS002G021082P04AtanH2) = N3.frac (-17187175633430279191186046322193880177352216700706068908392045989432383602765960128937231807948197) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-17187175633430279191186046322193880177352216700706068908392045989432383602765960128937231807948197 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2449877850855220865975064024303638812188771506621227880380441011045231399673873875147583978603797083 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082P04AtanDown ^ 2)) * q11EdgeS002G021082P04AtanH2)) = N3.frac (2449877850855220865975064024303638812188771506621227880380441011045231399673873875147583978603797083) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2449877850855220865975064024303638812188771506621227880380441011045231399673873875147583978603797083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2449877850855220865975064024303638812188771506621227880380441011045231399673873875147583978603797083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082P04AtanDown ^ 2)) * q11EdgeS002G021082P04AtanH2)) = q11EdgeS002G021082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P04AtanDown ^ 2) 1 4 q11EdgeS002G021082P04AtanH2 q11EdgeS002G021082P04AtanH1 q11EdgeS002G021082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_619f0235f7b1af30 : q11EdgeS002G021082P04AtanH0 = N3.frac (8912819669817537394739252928480511489534531296957056493506405220309405596945049189555549234813633455105130907476060095218813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G021082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P04AtanH0_exact : hsum (-q11EdgeS002G021082P04AtanDown ^ 2) 0 6 = q11EdgeS002G021082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G021082P04AtanDown = N3.frac (118971590987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118971590987 : Int) * (118971590987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14154239461978019634169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P04AtanDown ^ 2) = (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) := pow_two q11EdgeS002G021082P04AtanDown
  have hBridge8 : (q11EdgeS002G021082P04AtanDown ^ 2) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P04AtanDown ^ 2)) = N3.frac (-14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P04AtanH0 = N3.frac (8912819669817537394739252928480511489534531296957056493506405220309405596945049189555549234813633455105130907476060095218813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_619f0235f7b1af30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P04AtanH1 = N3.frac (2449877850855220865975064024303638812188771506621227880380441011045231399673873875147583978603797083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2290bb75da7a71a5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14154239461978019634169 : Int) * (2449877850855220865975064024303638812188771506621227880380441011045231399673873875147583978603797083 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-34676157753600868418507002509924655017899275196202978451829450103938413343305549836171914302044130820273583409509969329027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P04AtanDown ^ 2)) * q11EdgeS002G021082P04AtanH1) = N3.frac (-34676157753600868418507002509924655017899275196202978451829450103938413343305549836171914302044130820273583409509969329027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-34676157753600868418507002509924655017899275196202978451829450103938413343305549836171914302044130820273583409509969329027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8912819669817537394739252928480511489534531296957056493506405220309405596945049189555549234813633455105130907476060095218813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082P04AtanDown ^ 2)) * q11EdgeS002G021082P04AtanH1)) = N3.frac (8912819669817537394739252928480511489534531296957056493506405220309405596945049189555549234813633455105130907476060095218813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8912819669817537394739252928480511489534531296957056493506405220309405596945049189555549234813633455105130907476060095218813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8912819669817537394739252928480511489534531296957056493506405220309405596945049189555549234813633455105130907476060095218813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082P04AtanDown ^ 2)) * q11EdgeS002G021082P04AtanH1)) = q11EdgeS002G021082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P04AtanDown ^ 2) 0 5 q11EdgeS002G021082P04AtanH1 q11EdgeS002G021082P04AtanH0 q11EdgeS002G021082P04AtanH1_exact hBridge33
theorem q11EdgeS002G021082P04AtanP0_exact : (q11EdgeS002G021082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G021082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G021082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d8d7504057095bbb : q11EdgeS002G021082P04AtanP1 = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G021082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P04AtanP1_exact : (q11EdgeS002G021082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G021082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G021082P04AtanP1 = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d8d7504057095bbb
  have hBridge2 : q11EdgeS002G021082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082P04AtanDown = N3.frac (118971590987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118971590987 : Int) * (118971590987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14154239461978019634169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P04AtanDown ^ 2) = (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) := pow_two q11EdgeS002G021082P04AtanDown
  have hBridge10 : (q11EdgeS002G021082P04AtanDown ^ 2) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14154239461978019634169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14154239461978019634169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P04AtanP0 * (q11EdgeS002G021082P04AtanDown ^ 2)) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14154239461978019634169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14154239461978019634169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P04AtanP0 * (q11EdgeS002G021082P04AtanDown ^ 2)) = q11EdgeS002G021082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P04AtanDown ^ 2) 0 q11EdgeS002G021082P04AtanP0 q11EdgeS002G021082P04AtanP1 q11EdgeS002G021082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5f32cf718b199869 : q11EdgeS002G021082P04AtanP2 = N3.frac (200342494747015818721131809890638064592320561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G021082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P04AtanP2_exact : (q11EdgeS002G021082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G021082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G021082P04AtanP2 = N3.frac (200342494747015818721131809890638064592320561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5f32cf718b199869
  have hBridge2 : q11EdgeS002G021082P04AtanP1 = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d8d7504057095bbb
  have hBridge3 : q11EdgeS002G021082P04AtanDown = N3.frac (118971590987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118971590987 : Int) * (118971590987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14154239461978019634169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P04AtanDown ^ 2) = (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) := pow_two q11EdgeS002G021082P04AtanDown
  have hBridge10 : (q11EdgeS002G021082P04AtanDown ^ 2) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14154239461978019634169 : Int) * (14154239461978019634169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (200342494747015818721131809890638064592320561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P04AtanP1 * (q11EdgeS002G021082P04AtanDown ^ 2)) = N3.frac (200342494747015818721131809890638064592320561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (200342494747015818721131809890638064592320561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (200342494747015818721131809890638064592320561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P04AtanP1 * (q11EdgeS002G021082P04AtanDown ^ 2)) = q11EdgeS002G021082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P04AtanDown ^ 2) 1 q11EdgeS002G021082P04AtanP1 q11EdgeS002G021082P04AtanP2 q11EdgeS002G021082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5817aaa731acdc95 : q11EdgeS002G021082P04AtanP3 = N3.frac (2835695645059335406754847633366516742460161257898425168195996848809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G021082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P04AtanP3_exact : (q11EdgeS002G021082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G021082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G021082P04AtanP3 = N3.frac (2835695645059335406754847633366516742460161257898425168195996848809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5817aaa731acdc95
  have hBridge2 : q11EdgeS002G021082P04AtanP2 = N3.frac (200342494747015818721131809890638064592320561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5f32cf718b199869
  have hBridge3 : q11EdgeS002G021082P04AtanDown = N3.frac (118971590987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118971590987 : Int) * (118971590987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14154239461978019634169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P04AtanDown ^ 2) = (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) := pow_two q11EdgeS002G021082P04AtanDown
  have hBridge10 : (q11EdgeS002G021082P04AtanDown ^ 2) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (200342494747015818721131809890638064592320561 : Int) * (14154239461978019634169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2835695645059335406754847633366516742460161257898425168195996848809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P04AtanP2 * (q11EdgeS002G021082P04AtanDown ^ 2)) = N3.frac (2835695645059335406754847633366516742460161257898425168195996848809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2835695645059335406754847633366516742460161257898425168195996848809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2835695645059335406754847633366516742460161257898425168195996848809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P04AtanP2 * (q11EdgeS002G021082P04AtanDown ^ 2)) = q11EdgeS002G021082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P04AtanDown ^ 2) 2 q11EdgeS002G021082P04AtanP2 q11EdgeS002G021082P04AtanP3 q11EdgeS002G021082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ec5a2df74f11858c : q11EdgeS002G021082P04AtanP4 = N3.frac (40137115201458060918119508012051456446099244839323987947941905424404269783711454983354721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G021082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P04AtanP4_exact : (q11EdgeS002G021082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G021082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G021082P04AtanP4 = N3.frac (40137115201458060918119508012051456446099244839323987947941905424404269783711454983354721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec5a2df74f11858c
  have hBridge2 : q11EdgeS002G021082P04AtanP3 = N3.frac (2835695645059335406754847633366516742460161257898425168195996848809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5817aaa731acdc95
  have hBridge3 : q11EdgeS002G021082P04AtanDown = N3.frac (118971590987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118971590987 : Int) * (118971590987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14154239461978019634169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P04AtanDown ^ 2) = (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) := pow_two q11EdgeS002G021082P04AtanDown
  have hBridge10 : (q11EdgeS002G021082P04AtanDown ^ 2) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2835695645059335406754847633366516742460161257898425168195996848809 : Int) * (14154239461978019634169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (40137115201458060918119508012051456446099244839323987947941905424404269783711454983354721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P04AtanP3 * (q11EdgeS002G021082P04AtanDown ^ 2)) = N3.frac (40137115201458060918119508012051456446099244839323987947941905424404269783711454983354721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40137115201458060918119508012051456446099244839323987947941905424404269783711454983354721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (40137115201458060918119508012051456446099244839323987947941905424404269783711454983354721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P04AtanP3 * (q11EdgeS002G021082P04AtanDown ^ 2)) = q11EdgeS002G021082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P04AtanDown ^ 2) 3 q11EdgeS002G021082P04AtanP3 q11EdgeS002G021082P04AtanP4 q11EdgeS002G021082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e1870f07cd4b73fd : q11EdgeS002G021082P04AtanP5 = N3.frac (568110339874435537309718051692619745881269580703677815081470539371745175149139271781751548096720677216779061849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G021082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P04AtanP5_exact : (q11EdgeS002G021082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G021082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G021082P04AtanP5 = N3.frac (568110339874435537309718051692619745881269580703677815081470539371745175149139271781751548096720677216779061849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e1870f07cd4b73fd
  have hBridge2 : q11EdgeS002G021082P04AtanP4 = N3.frac (40137115201458060918119508012051456446099244839323987947941905424404269783711454983354721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec5a2df74f11858c
  have hBridge3 : q11EdgeS002G021082P04AtanDown = N3.frac (118971590987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118971590987 : Int) * (118971590987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14154239461978019634169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P04AtanDown ^ 2) = (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) := pow_two q11EdgeS002G021082P04AtanDown
  have hBridge10 : (q11EdgeS002G021082P04AtanDown ^ 2) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40137115201458060918119508012051456446099244839323987947941905424404269783711454983354721 : Int) * (14154239461978019634169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (568110339874435537309718051692619745881269580703677815081470539371745175149139271781751548096720677216779061849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P04AtanP4 * (q11EdgeS002G021082P04AtanDown ^ 2)) = N3.frac (568110339874435537309718051692619745881269580703677815081470539371745175149139271781751548096720677216779061849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (568110339874435537309718051692619745881269580703677815081470539371745175149139271781751548096720677216779061849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (568110339874435537309718051692619745881269580703677815081470539371745175149139271781751548096720677216779061849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P04AtanP4 * (q11EdgeS002G021082P04AtanDown ^ 2)) = q11EdgeS002G021082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P04AtanDown ^ 2) 4 q11EdgeS002G021082P04AtanP4 q11EdgeS002G021082P04AtanP5 q11EdgeS002G021082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9ef6839df6f453d1 : q11EdgeS002G021082P04AtanP6 = N3.frac (8041169791408480334061570723646739648985409515078945697885490236583330754379208968132523562371662968035982013501807614567058004718481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G021082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P04AtanP6_exact : (q11EdgeS002G021082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G021082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G021082P04AtanP6 = N3.frac (8041169791408480334061570723646739648985409515078945697885490236583330754379208968132523562371662968035982013501807614567058004718481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9ef6839df6f453d1
  have hBridge2 : q11EdgeS002G021082P04AtanP5 = N3.frac (568110339874435537309718051692619745881269580703677815081470539371745175149139271781751548096720677216779061849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e1870f07cd4b73fd
  have hBridge3 : q11EdgeS002G021082P04AtanDown = N3.frac (118971590987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118971590987 : Int) * (118971590987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14154239461978019634169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P04AtanDown ^ 2) = (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanDown) := pow_two q11EdgeS002G021082P04AtanDown
  have hBridge10 : (q11EdgeS002G021082P04AtanDown ^ 2) = N3.frac (14154239461978019634169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (568110339874435537309718051692619745881269580703677815081470539371745175149139271781751548096720677216779061849 : Int) * (14154239461978019634169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8041169791408480334061570723646739648985409515078945697885490236583330754379208968132523562371662968035982013501807614567058004718481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P04AtanP5 * (q11EdgeS002G021082P04AtanDown ^ 2)) = N3.frac (8041169791408480334061570723646739648985409515078945697885490236583330754379208968132523562371662968035982013501807614567058004718481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8041169791408480334061570723646739648985409515078945697885490236583330754379208968132523562371662968035982013501807614567058004718481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8041169791408480334061570723646739648985409515078945697885490236583330754379208968132523562371662968035982013501807614567058004718481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P04AtanP5 * (q11EdgeS002G021082P04AtanDown ^ 2)) = q11EdgeS002G021082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P04AtanDown ^ 2) 5 q11EdgeS002G021082P04AtanP5 q11EdgeS002G021082P04AtanP6 q11EdgeS002G021082P04AtanP5_exact hBridge19
def q11EdgeS002G021082P04AtanSeries : QI := ⟨((16664849444827897985178427480976944162525110595735805303401988513019965632903407306566388230694152570610981737978096718575981356345941998775835728144110426409773 : Rat) / (45045 * 2 ^ 520)), ((16664849444975146877018331006954132349515240493462115421604517723942943587748990379605129913013052884853065861994254608444533052240308111624696680018382947464403 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G021082P04AtanShifted : QI := ⟨((16664849444827897985178427480976944162525110595735805303401988513019965632903407306566388230694152570610981737978096718575981356345941998775835728144110426409773 : Rat) / (45045 * 2 ^ 520)), ((16664849444975146877018331006954132349515240493462115421604517723942943587748990379605129913013052884853065861994254608444533052240308111624696680018382947464403 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G021082P04AtanPositive : QI := ⟨((4314417817643104427555370798346934283718435839263014274635941976276163453348441826272050590308008535573422823581333035560578766747641225912309565888292283806564053190813968057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4314417817645912977295455743119247334437096750850974775579741633976899803126827314578787987770076499295875671473143375315464106041329794999806635280456335083838633054570780999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G021082P04AtanValue : QI := ⟨((804299155711 : Rat) / 549755813888), ((3141793577 : Rat) / 2147483648)⟩
private theorem root158SharedFracBridge_7496925b89b9da0a : q11EdgeS002G021082P04AtanSeries.lo = N3.frac (16664849444827897985178427480976944162525110595735805303401988513019965632903407306566388230694152570610981737978096718575981356345941998775835728144110426409773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73510f8515b03dda : q11EdgeS002G021082P04AtanSeries.hi = N3.frac (16664849444975146877018331006954132349515240493462115421604517723942943587748990379605129913013052884853065861994254608444533052240308111624696680018382947464403) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P04AtanSeries_exact : atser q11EdgeS002G021082P04AtanRatio = q11EdgeS002G021082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G021082P04AtanRatio q11EdgeS002G021082P04AtanDown q11EdgeS002G021082P04AtanUp q11EdgeS002G021082P04AtanH0 q11EdgeS002G021082P04AtanP6 q11EdgeS002G021082P04AtanSeries
    q11EdgeS002G021082P04AtanDown_exact q11EdgeS002G021082P04AtanUp_exact q11EdgeS002G021082P04AtanH0_exact q11EdgeS002G021082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P04AtanDown = N3.frac (118971590987) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G021082P04AtanUp = N3.frac (29742897747) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G021082P04AtanH0 = N3.frac (8912819669817537394739252928480511489534531296957056493506405220309405596945049189555549234813633455105130907476060095218813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_619f0235f7b1af30
  have hBridge7 : q11EdgeS002G021082P04AtanP6 = N3.frac (8041169791408480334061570723646739648985409515078945697885490236583330754379208968132523562371662968035982013501807614567058004718481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9ef6839df6f453d1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (118971590987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118971590987 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G021082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (118971590987 : Int) * (8912819669817537394739252928480511489534531296957056493506405220309405596945049189555549234813633455105130907476060095218813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1060372336298420447846495964921125376333456388474325562848896463335332228268834968894398635880388420592107261409333962142604894503638431 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanH0) = N3.frac (1060372336298420447846495964921125376333456388474325562848896463335332228268834968894398635880388420592107261409333962142604894503638431) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (118971590987 : Int) * (8041169791408480334061570723646739648985409515078945697885490236583330754379208968132523562371662968035982013501807614567058004718481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (956670763480469828947206316608473518595168090358670336584015815188773890852141408453264910474621670312191306809225767105434168021271437611930747 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanP6) = N3.frac (956670763480469828947206316608473518595168090358670336584015815188773890852141408453264910474621670312191306809225767105434168021271437611930747) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (956670763480469828947206316608473518595168090358670336584015815188773890852141408453264910474621670312191306809225767105434168021271437611930747 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (956670763480469828947206316608473518595168090358670336584015815188773890852141408453264910474621670312191306809225767105434168021271437611930747 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanP6) / (13 : Rat)) = N3.frac (956670763480469828947206316608473518595168090358670336584015815188773890852141408453264910474621670312191306809225767105434168021271437611930747) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1060372336298420447846495964921125376333456388474325562848896463335332228268834968894398635880388420592107261409333962142604894503638431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (956670763480469828947206316608473518595168090358670336584015815188773890852141408453264910474621670312191306809225767105434168021271437611930747 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16664849444827897985178427480976944162525110595735805303401988513019965632903407306566388230694152570610981737978096718575981356345941998775835728144110426409773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanH0) - ((q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanP6) / (13 : Rat))) = N3.frac (16664849444827897985178427480976944162525110595735805303401988513019965632903407306566388230694152570610981737978096718575981356345941998775835728144110426409773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1060372336298420447846495964921125376333456388474325562848896463335332228268834968894398635880388420592107261409333962142604894503638431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (956670763480469828947206316608473518595168090358670336584015815188773890852141408453264910474621670312191306809225767105434168021271437611930747 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16664849444834527713569347136891548302299207317219669818268174098452492862502665509629993570654733696440570866153360204332169290911982657560223139206761106486483 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanH0) + ((q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanP6) / (13 : Rat))) = N3.frac (16664849444834527713569347136891548302299207317219669818268174098452492862502665509629993570654733696440570866153360204332169290911982657560223139206761106486483) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29742897747 : Int) * 1099511627776 - (118971590987 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G021082P04AtanUp - q11EdgeS002G021082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((16664849444834527713569347136891548302299207317219669818268174098452492862502665509629993570654733696440570866153360204332169290911982657560223139206761106486483 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16664849444975146877018331006954132349515240493462115421604517723942943587748990379605129913013052884853065861994254608444533052240308111624696680018382947464403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanH0) + ((q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G021082P04AtanUp - q11EdgeS002G021082P04AtanDown)) = N3.frac (16664849444975146877018331006954132349515240493462115421604517723942943587748990379605129913013052884853065861994254608444533052240308111624696680018382947464403) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G021082P04AtanSeries.lo = N3.frac (16664849444827897985178427480976944162525110595735805303401988513019965632903407306566388230694152570610981737978096718575981356345941998775835728144110426409773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7496925b89b9da0a
  have hBridge52 : q11EdgeS002G021082P04AtanSeries.hi = N3.frac (16664849444975146877018331006954132349515240493462115421604517723942943587748990379605129913013052884853065861994254608444533052240308111624696680018382947464403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73510f8515b03dda
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (16664849444827897985178427480976944162525110595735805303401988513019965632903407306566388230694152570610981737978096718575981356345941998775835728144110426409773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16664849444827897985178427480976944162525110595735805303401988513019965632903407306566388230694152570610981737978096718575981356345941998775835728144110426409773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanH0) - ((q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanP6) / (13 : Rat))) = q11EdgeS002G021082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (16664849444975146877018331006954132349515240493462115421604517723942943587748990379605129913013052884853065861994254608444533052240308111624696680018382947464403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16664849444975146877018331006954132349515240493462115421604517723942943587748990379605129913013052884853065861994254608444533052240308111624696680018382947464403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanH0) + ((q11EdgeS002G021082P04AtanDown * q11EdgeS002G021082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G021082P04AtanUp - q11EdgeS002G021082P04AtanDown)) = q11EdgeS002G021082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0da92e5cd1e38c33 : q11EdgeS002G021082P04AtanShifted.lo = N3.frac (16664849444827897985178427480976944162525110595735805303401988513019965632903407306566388230694152570610981737978096718575981356345941998775835728144110426409773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e3ed16f7f6eea8df : q11EdgeS002G021082P04AtanShifted.hi = N3.frac (16664849444975146877018331006954132349515240493462115421604517723942943587748990379605129913013052884853065861994254608444533052240308111624696680018382947464403) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P04AtanShifted_exact : atanS q11EdgeS002G021082P04AtanReduced = q11EdgeS002G021082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G021082P04AtanReduced q11EdgeS002G021082P04AtanRatio q11EdgeS002G021082P04AtanIndex q11EdgeS002G021082P04AtanSeries q11EdgeS002G021082P04AtanShifted
    q11EdgeS002G021082P04AtanIndex_exact q11EdgeS002G021082P04AtanRatio_exact q11EdgeS002G021082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P04AtanSeries.lo = N3.frac (16664849444827897985178427480976944162525110595735805303401988513019965632903407306566388230694152570610981737978096718575981356345941998775835728144110426409773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7496925b89b9da0a
  have hBridge5 : q11EdgeS002G021082P04AtanSeries.hi = N3.frac (16664849444975146877018331006954132349515240493462115421604517723942943587748990379605129913013052884853065861994254608444533052240308111624696680018382947464403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73510f8515b03dda
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16664849444827897985178427480976944162525110595735805303401988513019965632903407306566388230694152570610981737978096718575981356345941998775835728144110426409773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16664849444827897985178427480976944162525110595735805303401988513019965632903407306566388230694152570610981737978096718575981356345941998775835728144110426409773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G021082P04AtanSeries.lo) = N3.frac (16664849444827897985178427480976944162525110595735805303401988513019965632903407306566388230694152570610981737978096718575981356345941998775835728144110426409773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16664849444975146877018331006954132349515240493462115421604517723942943587748990379605129913013052884853065861994254608444533052240308111624696680018382947464403 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16664849444975146877018331006954132349515240493462115421604517723942943587748990379605129913013052884853065861994254608444533052240308111624696680018382947464403 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G021082P04AtanSeries.hi) = N3.frac (16664849444975146877018331006954132349515240493462115421604517723942943587748990379605129913013052884853065861994254608444533052240308111624696680018382947464403) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G021082P04AtanShifted.lo = N3.frac (16664849444827897985178427480976944162525110595735805303401988513019965632903407306566388230694152570610981737978096718575981356345941998775835728144110426409773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0da92e5cd1e38c33
  have hBridge17 : q11EdgeS002G021082P04AtanShifted.hi = N3.frac (16664849444975146877018331006954132349515240493462115421604517723942943587748990379605129913013052884853065861994254608444533052240308111624696680018382947464403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3ed16f7f6eea8df
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (16664849444827897985178427480976944162525110595735805303401988513019965632903407306566388230694152570610981737978096718575981356345941998775835728144110426409773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16664849444827897985178427480976944162525110595735805303401988513019965632903407306566388230694152570610981737978096718575981356345941998775835728144110426409773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G021082P04AtanSeries.lo) = q11EdgeS002G021082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (16664849444975146877018331006954132349515240493462115421604517723942943587748990379605129913013052884853065861994254608444533052240308111624696680018382947464403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16664849444975146877018331006954132349515240493462115421604517723942943587748990379605129913013052884853065861994254608444533052240308111624696680018382947464403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G021082P04AtanSeries.hi) = q11EdgeS002G021082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G021082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_eb013910e63f3fad : q11EdgeS002G021082P04AtanPositive.lo = N3.frac (4314417817643104427555370798346934283718435839263014274635941976276163453348441826272050590308008535573422823581333035560578766747641225912309565888292283806564053190813968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_906a8b1a2abc5a83 : q11EdgeS002G021082P04AtanPositive.hi = N3.frac (4314417817645912977295455743119247334437096750850974775579741633976899803126827314578787987770076499295875671473143375315464106041329794999806635280456335083838633054570780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P04AtanPositive_exact : atanP q11EdgeS002G021082P04AtanMagnitude = q11EdgeS002G021082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G021082P04AtanMagnitude q11EdgeS002G021082P04AtanReduced q11EdgeS002G021082P04AtanShifted q11EdgeS002G021082P04AtanPositive
    q11EdgeS002G021082P04AtanReduced_exact q11EdgeS002G021082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P04AtanMagnitude = N3.frac (8254610876394544510171) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (1 : Int) * 893182176650000000000 < (8254610876394544510171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7361428699744544510170 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G021082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G021082P04AtanShifted.lo = N3.frac (16664849444827897985178427480976944162525110595735805303401988513019965632903407306566388230694152570610981737978096718575981356345941998775835728144110426409773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0da92e5cd1e38c33
  have hBridge24 : q11EdgeS002G021082P04AtanShifted.hi = N3.frac (16664849444975146877018331006954132349515240493462115421604517723942943587748990379605129913013052884853065861994254608444533052240308111624696680018382947464403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3ed16f7f6eea8df
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16664849444975146877018331006954132349515240493462115421604517723942943587748990379605129913013052884853065861994254608444533052240308111624696680018382947464403 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4314417817643104427555370798346934283718435839263014274635941976276163453348441826272050590308008535573422823581333035560578766747641225912309565888292283806564053190813968057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082P04AtanShifted.hi) = N3.frac (4314417817643104427555370798346934283718435839263014274635941976276163453348441826272050590308008535573422823581333035560578766747641225912309565888292283806564053190813968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16664849444827897985178427480976944162525110595735805303401988513019965632903407306566388230694152570610981737978096718575981356345941998775835728144110426409773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4314417817645912977295455743119247334437096750850974775579741633976899803126827314578787987770076499295875671473143375315464106041329794999806635280456335083838633054570780999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082P04AtanShifted.lo) = N3.frac (4314417817645912977295455743119247334437096750850974775579741633976899803126827314578787987770076499295875671473143375315464106041329794999806635280456335083838633054570780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G021082P04AtanPositive.lo = N3.frac (4314417817643104427555370798346934283718435839263014274635941976276163453348441826272050590308008535573422823581333035560578766747641225912309565888292283806564053190813968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb013910e63f3fad
  have hBridge46 : q11EdgeS002G021082P04AtanPositive.hi = N3.frac (4314417817645912977295455743119247334437096750850974775579741633976899803126827314578787987770076499295875671473143375315464106041329794999806635280456335083838633054570780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_906a8b1a2abc5a83
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4314417817643104427555370798346934283718435839263014274635941976276163453348441826272050590308008535573422823581333035560578766747641225912309565888292283806564053190813968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4314417817643104427555370798346934283718435839263014274635941976276163453348441826272050590308008535573422823581333035560578766747641225912309565888292283806564053190813968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082P04AtanShifted.hi) = q11EdgeS002G021082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4314417817645912977295455743119247334437096750850974775579741633976899803126827314578787987770076499295875671473143375315464106041329794999806635280456335083838633054570780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4314417817645912977295455743119247334437096750850974775579741633976899803126827314578787987770076499295875671473143375315464106041329794999806635280456335083838633054570780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082P04AtanShifted.lo) = q11EdgeS002G021082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G021082P04AtanValue_exact : atanI q11EdgeS002G021082P04AtanArgument = q11EdgeS002G021082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G021082P04AtanArgument q11EdgeS002G021082P04AtanMagnitude q11EdgeS002G021082P04AtanPositive q11EdgeS002G021082P04AtanValue
    q11EdgeS002G021082P04AtanMagnitude_exact q11EdgeS002G021082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P04AtanArgument = N3.frac (8254610876394544510171) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (0 : Int) * 893182176650000000000 ≤ (8254610876394544510171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8254610876394544510171 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G021082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082P04AtanPositive.lo = N3.frac (4314417817643104427555370798346934283718435839263014274635941976276163453348441826272050590308008535573422823581333035560578766747641225912309565888292283806564053190813968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb013910e63f3fad
  have hBridge10 : q11EdgeS002G021082P04AtanPositive.hi = N3.frac (4314417817645912977295455743119247334437096750850974775579741633976899803126827314578787987770076499295875671473143375315464106041329794999806635280456335083838633054570780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_906a8b1a2abc5a83
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1608598311422 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4314417817643104427555370798346934283718435839263014274635941976276163453348441826272050590308008535573422823581333035560578766747641225912309565888292283806564053190813968057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 778428995918494668288128722934002226767746869027803629706650261478637660999175051927330104210234616027634289177220068622578978945739841800373344620415432640112748749737951232 rfl
  have hInt13 : (4314417817643104427555370798346934283718435839263014274635941976276163453348441826272050590308008535573422823581333035560578766747641225912309565888292283806564053190813968057 : Int) * 1099511627776 < ((1608598311422 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2170568602735139542406753874937981849464225950252393439138846932039169276181796254567007921966172439149599524553298799349624847476448308801370325884853405759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G021082P04AtanPositive.lo) = N3.frac (1608598311422) 1099511627776 := root129_rdn_cert (1608598311422 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1608598311424 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4314417817645912977295455743119247334437096750850974775579741633976899803126827314578787987770076499295875671473143375315464106041329794999806635280456335083838633054570780999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 917464493675519800710230217385323669598245446457152493829390486605955833175653616725230085649674625781717078808285455691947873121689428206552593222051817145878453218101428223 rfl
  have hInt17 : (4314417817645912977295455743119247334437096750850974775579741633976899803126827314578787987770076499295875671473143375315464106041329794999806635280456335083838633054570780999 : Int) * 1099511627776 ≤ (1608598311424 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2031533104978114409984652380486660406633727372823044575016106706911851104005317689769107940526732429395516734922233412280255953300498722395191077283217021254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G021082P04AtanPositive.hi) = N3.frac (1608598311424) 1099511627776 := root129_rup_cert (1608598311424 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G021082P04AtanValue.lo = N3.frac (804299155711) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G021082P04AtanValue.hi = N3.frac (3141793577) (2147483648) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1608598311422 : Int) * 549755813888 = (804299155711 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G021082P04AtanPositive.lo) = q11EdgeS002G021082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1608598311424 : Int) * 2147483648 = (3141793577 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G021082P04AtanPositive.hi) = q11EdgeS002G021082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G021082P04 : EV := ⟨⟨((-307268208349 : Rat) / 549755813888), ((-614536415149 : Rat) / 1099511627776)⟩, ⟨((550951419353 : Rat) / 1099511627776), ((1101902840593 : Rat) / 2199023255552)⟩, ⟨((804299155711 : Rat) / 549755813888), ((3141793577 : Rat) / 2147483648)⟩⟩
theorem q11EdgeS002G021082P04AtU_exact : edge q11EdgeS002G021082P04U q11EdgeS002G021082Y = q11EdgeS002G021082P04 := by
  refine q11Edge082_exact q11EdgeS002G021082P04U q11EdgeS002G021082Y q11EdgeS002G021082P04LogArgument q11EdgeS002G021082P04AtanArgument q11EdgeS002G021082P04LogValue q11EdgeS002G021082P04AtanValue q11EdgeS002G021082P04
    q11EdgeS002G021082P04LogArgument_exact q11EdgeS002G021082P04AtanArgument_exact q11EdgeS002G021082P04LogValue_exact q11EdgeS002G021082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P04U = N3.frac (8254610876394544510171) (5030425598317546645000) := rfl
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
  have hInt18 : (0 : Int) * 5030425598317546645000 ≤ (8254610876394544510171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8254610876394544510171 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G021082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006085119663509329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006085119663509328 rfl
  have hInt22 : (0 : Int) * 1006085119663509329 ≤ (178636435330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178636435330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G021082P04LogValue.lo = N3.frac (550951419353) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G021082P04LogValue.hi = N3.frac (1101902840593) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (550951419353 : Int) * (1099511627776 : Int) = (550951419353 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P04LogValue.lo) = N3.frac (550951419353) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1101902840593 : Int) * (2199023255552 : Int) = (1101902840593 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P04LogValue.hi) = N3.frac (1101902840593) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G021082P04AtanValue.lo = N3.frac (804299155711) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G021082P04AtanValue.hi = N3.frac (3141793577) (2147483648) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((550951419353 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-548560208423 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P04LogValue.lo) - (1 : Rat)) = N3.frac (-548560208423) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8254610876394544510171 : Int) * (-548560208423 : Int) * (5531011438012184438586757611520000 : Int) = (-4528151062805754027279554203370333 : Int) * 5030425598317546645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P04LogValue.lo) - (1 : Rat))) = N3.frac (-4528151062805754027279554203370333) (5531011438012184438586757611520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4321102685947019092645904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (178636435330000000 : Int) * (804299155711 : Int) * (4321102685947019092645904384 : Int) = (1122477610274544153668984375 : Int) * 1006085119663509329 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G021082Y * q11EdgeS002G021082P04AtanValue.lo) = N3.frac (1122477610274544153668984375) (4321102685947019092645904384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4321102685947019092645904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4528151062805754027279554203370333 : Int) * 4321102685947019092645904384 + (1122477610274544153668984375 : Int) * 5531011438012184438586757611520000) * (5531011438012184438586757611520000 : Int) = (-3091379721654337510583254203370333 : Int) * 5531011438012184438586757611520000 * 4321102685947019092645904384 := rfl
  have hBridge57 : ((q11EdgeS002G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P04AtanValue.lo)) = N3.frac (-3091379721654337510583254203370333) (5531011438012184438586757611520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1101902840593 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1097120414959 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1097120414959) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8254610876394544510171 : Int) * (-1097120414959 : Int) * (11062022876024368877173515223040000 : Int) = (-9056302110035057330802602916047989 : Int) * 5030425598317546645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9056302110035057330802602916047989) (11062022876024368877173515223040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (16879307366980543330648064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (178636435330000000 : Int) * (3141793577 : Int) * (16879307366980543330648064 : Int) = (4384678165140389651640625 : Int) * 1006085119663509329 * 2147483648 := rfl
  have hBridge72 : (q11EdgeS002G021082Y * q11EdgeS002G021082P04AtanValue.hi) = N3.frac (4384678165140389651640625) (16879307366980543330648064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (16879307366980543330648064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9056302110035057330802602916047989 : Int) * 16879307366980543330648064 + (4384678165140389651640625 : Int) * 11062022876024368877173515223040000) * (11062022876024368877173515223040000 : Int) = (-6182759427728651568703402916047989 : Int) * 11062022876024368877173515223040000 * 16879307366980543330648064 := rfl
  have hBridge77 : ((q11EdgeS002G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P04AtanValue.hi)) = N3.frac (-6182759427728651568703402916047989) (11062022876024368877173515223040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5531011438012184438586757611520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-614536416698 : Int) * 5531011438012184438586757611520000 ≤ (-3091379721654337510583254203370333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1781541080293409462868942983790592 rfl
  have hInt80 : (-3091379721654337510583254203370333 : Int) * 1099511627776 < ((-614536416698 : Int)+1) * 5531011438012184438586757611520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3749470357718774975717814627729407 rfl
  have hBridge81 : (rdn ((q11EdgeS002G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P04AtanValue.lo))) = N3.frac (-614536416698) 1099511627776 := root129_rdn_cert (-614536416698 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11062022876024368877173515223040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-614536415149 : Int)-1) * 11062022876024368877173515223040000 < (-6182759427728651568703402916047989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9968617080828271716644826734657535 rfl
  have hInt84 : (-6182759427728651568703402916047989 : Int) * 1099511627776 ≤ (-614536415149 : Int) * 11062022876024368877173515223040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1093405795196097160528688488382464 rfl
  have hBridge85 : (rup ((q11EdgeS002G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P04AtanValue.hi))) = N3.frac (-614536415149) 1099511627776 := root129_rup_cert (-614536415149 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G021082P04.g.lo = N3.frac (-307268208349) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-614536416698 : Int) * 549755813888 = (-307268208349 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P04AtanValue.lo))) = q11EdgeS002G021082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G021082P04.g.hi = N3.frac (-614536415149) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-614536415149 : Int) * 1099511627776 = (-614536415149 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P04AtanValue.hi))) = q11EdgeS002G021082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G021082P04.l.lo = N3.frac (550951419353) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (550951419353 : Int) * 1099511627776 = (550951419353 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P04LogValue.lo) = q11EdgeS002G021082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G021082P04.l.hi = N3.frac (1101902840593) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1101902840593 : Int) * 2199023255552 = (1101902840593 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P04LogValue.hi) = q11EdgeS002G021082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G021082P04.a.lo = N3.frac (804299155711) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (804299155711 : Int) * 549755813888 = (804299155711 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G021082P04AtanValue.lo = q11EdgeS002G021082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G021082P04.a.hi = N3.frac (3141793577) (2147483648) := rfl
  have hInt112 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (3141793577 : Int) * 2147483648 = (3141793577 : Int) * 2147483648 := rfl
  have hBridge115 : q11EdgeS002G021082P04AtanValue.hi = q11EdgeS002G021082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G021082P04_exact : edge (q11EdgeS002G021082X - pinnedEdge 4) q11EdgeS002G021082Y = q11EdgeS002G021082P04 := by
  rw [q11EdgeS002G021082P04U_exact]
  exact q11EdgeS002G021082P04AtU_exact

end Li2Lean.P0.Q11Data
end
