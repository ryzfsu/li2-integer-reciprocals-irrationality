/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G035.Coordinates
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
def q11EdgeS003G035082F03U : Rat := ((30352535019844912690149 : Rat) / 5244950450726883005000)
def q11EdgeS003G035082F03LogArgument : Rat := ((927699105424196050225806415109636820081642201 : Rat) / 27509505230580133188872563402957830025000000)
def q11EdgeS003G035082F03AtanArgument : Rat := ((10117511673281637563383 : Rat) / 844769744650000000000)
theorem q11EdgeS003G035082F03U_exact : q11EdgeS003G035082X + frequencyEdge 3 = q11EdgeS003G035082F03U := by
  have hBridge1 : q11EdgeS003G035082X = N3.frac (11995208442300822172649) (5244950450726883005000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11995208442300822172649 : Int) * 2 + (7 : Int) * 5244950450726883005000) * (5244950450726883005000 : Int) = (30352535019844912690149 : Int) * 5244950450726883005000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G035082X + frequencyEdge 3) = N3.frac (30352535019844912690149) (5244950450726883005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G035082F03U = N3.frac (30352535019844912690149) (5244950450726883005000) := rfl
  have hInt9 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30352535019844912690149 : Int) * 5244950450726883005000 = (30352535019844912690149 : Int) * 5244950450726883005000 := rfl
  have hBridge12 : (q11EdgeS003G035082X + frequencyEdge 3) = q11EdgeS003G035082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G035082F03LogArgument_exact : q11EdgeS003G035082F03U ^ 2 + q11EdgeS003G035082Y ^ 2 = q11EdgeS003G035082F03LogArgument := by
  have hBridge1 : q11EdgeS003G035082F03U = N3.frac (30352535019844912690149) (5244950450726883005000) := rfl
  have hInt2 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30352535019844912690149 : Int) * (30352535019844912690149 : Int) * (27509505230580133188872563402957830025000000 : Int) = (921276382130911814393203915109636820081642201 : Int) * 5244950450726883005000 * 5244950450726883005000 := rfl
  have hBridge6 : (q11EdgeS003G035082F03U * q11EdgeS003G035082F03U) = N3.frac (921276382130911814393203915109636820081642201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F03U ^ 2) = (q11EdgeS003G035082F03U * q11EdgeS003G035082F03U) := pow_two q11EdgeS003G035082F03U
  have hBridge8 : (q11EdgeS003G035082F03U ^ 2) = N3.frac (921276382130911814393203915109636820081642201) (27509505230580133188872563402957830025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt10 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100380209223205327554902536118313201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (506861846790000000 : Int) * (506861846790000000 : Int) * (1100380209223205327554902536118313201 : Int) = (256908931731369433304100000000000000 : Int) * 1048990090145376601 * 1048990090145376601 := rfl
  have hBridge14 : (q11EdgeS003G035082Y * q11EdgeS003G035082Y) = N3.frac (256908931731369433304100000000000000) (1100380209223205327554902536118313201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G035082Y ^ 2) = (q11EdgeS003G035082Y * q11EdgeS003G035082Y) := pow_two q11EdgeS003G035082Y
  have hBridge16 : (q11EdgeS003G035082Y ^ 2) = N3.frac (256908931731369433304100000000000000) (1100380209223205327554902536118313201) := hBridge15.trans hBridge14
  have hInt17 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1100380209223205327554902536118313201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((921276382130911814393203915109636820081642201 : Int) * 1100380209223205327554902536118313201 + (256908931731369433304100000000000000 : Int) * 27509505230580133188872563402957830025000000) * (27509505230580133188872563402957830025000000 : Int) = (927699105424196050225806415109636820081642201 : Int) * 27509505230580133188872563402957830025000000 * 1100380209223205327554902536118313201 := rfl
  have hBridge21 : ((q11EdgeS003G035082F03U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = N3.frac (927699105424196050225806415109636820081642201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G035082F03LogArgument = N3.frac (927699105424196050225806415109636820081642201) (27509505230580133188872563402957830025000000) := rfl
  have hInt23 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (927699105424196050225806415109636820081642201 : Int) * 27509505230580133188872563402957830025000000 = (927699105424196050225806415109636820081642201 : Int) * 27509505230580133188872563402957830025000000 := rfl
  have hBridge26 : ((q11EdgeS003G035082F03U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = q11EdgeS003G035082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G035082F03AtanArgument_exact : q11EdgeS003G035082F03U / q11EdgeS003G035082Y = q11EdgeS003G035082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G035082F03U = N3.frac (30352535019844912690149) (5244950450726883005000) := rfl
  have hBridge2 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (506861846790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30352535019844912690149 : Int) * 1048990090145376601 * (844769744650000000000 : Int) = (10117511673281637563383 : Int) * 5244950450726883005000 * (506861846790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G035082F03U / q11EdgeS003G035082Y) = N3.frac (10117511673281637563383) (844769744650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G035082F03AtanArgument = N3.frac (10117511673281637563383) (844769744650000000000) := rfl
  have hInt10 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10117511673281637563383 : Int) * 844769744650000000000 = (10117511673281637563383 : Int) * 844769744650000000000 := rfl
  have hBridge13 : (q11EdgeS003G035082F03U / q11EdgeS003G035082Y) = q11EdgeS003G035082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G035082F03LogK : Int := 5
def q11EdgeS003G035082F03LogDown : Rat := ((1158708536537 : Rat) / 1099511627776)
def q11EdgeS003G035082F03LogUp : Rat := ((579354268269 : Rat) / 549755813888)
def q11EdgeS003G035082F03LogY : Rat := ((59196908761 : Rat) / 2258220164313)
theorem q11EdgeS003G035082F03LogK_exact : logRed q11EdgeS003G035082F03LogArgument = q11EdgeS003G035082F03LogK := by
  have hBridge1 : q11EdgeS003G035082F03LogArgument = N3.frac (927699105424196050225806415109636820081642201) (27509505230580133188872563402957830025000000) := rfl
  have hInt2 : (27509505230580133188872563402957830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9497382003155421465680175395557811108802199 : Int) * 927699105424196050225806415109636820081642201 + (320278853230881579558680961370297528782305680 : Int) * 27509505230580133188872563402957830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G035082F03LogArgument.num = (927699105424196050225806415109636820081642201 : Int) ∧ q11EdgeS003G035082F03LogArgument.den = (27509505230580133188872563402957830025000000 : Nat) := N3.canonical hInt2 (-9497382003155421465680175395557811108802199) (320278853230881579558680961370297528782305680) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 927699105424196050225806415109636820081642201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (927699105424196050225806415109636820081642201 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 927699105424196050225806415109636820081642201 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27509505230580133188872563402957830025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27509505230580133188872563402957830025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27509505230580133188872563402957830025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (880304167378564262043922028894650560800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (927699105424196050225806415109636820081642201 : Int) * 1 * (880304167378564262043922028894650560800000000 : Int) = (927699105424196050225806415109636820081642201 : Int) * 27509505230580133188872563402957830025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G035082F03LogArgument / pow2z (5 : Int)) = N3.frac (927699105424196050225806415109636820081642201) (880304167378564262043922028894650560800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (880304167378564262043922028894650560800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 880304167378564262043922028894650560799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (927699105424196050225806415109636820081642201 : Int) * 3 ≤ (4 : Int) * 880304167378564262043922028894650560800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 738119353241668897498268870249691782955073397 rfl
  have hBridge42 : (q11EdgeS003G035082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (880304167378564262043922028894650560800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 880304167378564262043922028894650560799999999 rfl
  have hInt45 : (2 : Int) * 880304167378564262043922028894650560800000000 ≤ (927699105424196050225806415109636820081642201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1022488981515459626589575187539609338644926603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G035082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G035082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G035082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 927699105424196050225806415109636820081642201 : Int) - (Nat.log2 27509505230580133188872563402957830025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G035082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G035082F03LogDown_exact : rdn (q11EdgeS003G035082F03LogArgument / pow2z q11EdgeS003G035082F03LogK) = q11EdgeS003G035082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G035082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G035082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F03LogArgument = N3.frac (927699105424196050225806415109636820081642201) (27509505230580133188872563402957830025000000) := rfl
  have hInt10 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (880304167378564262043922028894650560800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (927699105424196050225806415109636820081642201 : Int) * 1 * (880304167378564262043922028894650560800000000 : Int) = (927699105424196050225806415109636820081642201 : Int) * 27509505230580133188872563402957830025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F03LogArgument / pow2z q11EdgeS003G035082F03LogK) = N3.frac (927699105424196050225806415109636820081642201) (880304167378564262043922028894650560800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (880304167378564262043922028894650560800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1158708536537 : Int) * 880304167378564262043922028894650560800000000 ≤ (927699105424196050225806415109636820081642201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658338422803993323203562499576521687125374976 rfl
  have hInt18 : (927699105424196050225806415109636820081642201 : Int) * 1099511627776 < ((1158708536537 : Int)+1) * 880304167378564262043922028894650560800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221965744574570938840359529318128873674625023 rfl
  have hBridge19 : (rdn (q11EdgeS003G035082F03LogArgument / pow2z q11EdgeS003G035082F03LogK)) = N3.frac (1158708536537) 1099511627776 := root129_rdn_cert (1158708536537 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082F03LogDown = N3.frac (1158708536537) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158708536537 : Int) * 1099511627776 = (1158708536537 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G035082F03LogArgument / pow2z q11EdgeS003G035082F03LogK)) = q11EdgeS003G035082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082F03LogUp_exact : rup (q11EdgeS003G035082F03LogArgument / pow2z q11EdgeS003G035082F03LogK) = q11EdgeS003G035082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G035082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G035082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F03LogArgument = N3.frac (927699105424196050225806415109636820081642201) (27509505230580133188872563402957830025000000) := rfl
  have hInt10 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (880304167378564262043922028894650560800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (927699105424196050225806415109636820081642201 : Int) * 1 * (880304167378564262043922028894650560800000000 : Int) = (927699105424196050225806415109636820081642201 : Int) * 27509505230580133188872563402957830025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F03LogArgument / pow2z q11EdgeS003G035082F03LogK) = N3.frac (927699105424196050225806415109636820081642201) (880304167378564262043922028894650560800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (880304167378564262043922028894650560800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1158708536538 : Int)-1) * 880304167378564262043922028894650560800000000 < (927699105424196050225806415109636820081642201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 658338422803993323203562499576521687125374975 rfl
  have hInt18 : (927699105424196050225806415109636820081642201 : Int) * 1099511627776 ≤ (1158708536538 : Int) * 880304167378564262043922028894650560800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 221965744574570938840359529318128873674625024 rfl
  have hBridge19 : (rup (q11EdgeS003G035082F03LogArgument / pow2z q11EdgeS003G035082F03LogK)) = N3.frac (1158708536538) 1099511627776 := root129_rup_cert (1158708536538 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082F03LogUp = N3.frac (579354268269) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158708536538 : Int) * 549755813888 = (579354268269 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G035082F03LogArgument / pow2z q11EdgeS003G035082F03LogK)) = q11EdgeS003G035082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082F03LogY_exact : logCoordinate q11EdgeS003G035082F03LogDown = q11EdgeS003G035082F03LogY := by
  have hBridge1 : q11EdgeS003G035082F03LogDown = N3.frac (1158708536537) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1158708536537 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (59196908761 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G035082F03LogDown - (1 : Rat)) = N3.frac (59196908761) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1158708536537 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2258220164313 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G035082F03LogDown + (1 : Rat)) = N3.frac (2258220164313) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59196908761 : Int) * 1099511627776 * (2258220164313 : Int) = (59196908761 : Int) * 1099511627776 * (2258220164313 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G035082F03LogDown - (1 : Rat)) / (q11EdgeS003G035082F03LogDown + (1 : Rat))) = N3.frac (59196908761) (2258220164313) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G035082F03LogDown = ((q11EdgeS003G035082F03LogDown - (1 : Rat)) / (q11EdgeS003G035082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G035082F03LogDown = N3.frac (59196908761) (2258220164313) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G035082F03LogY = N3.frac (59196908761) (2258220164313) := rfl
  have hInt23 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59196908761 : Int) * 2258220164313 = (59196908761 : Int) * 2258220164313 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G035082F03LogDown = q11EdgeS003G035082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G035082F03LogH0 : Rat := ((16396004501830299222164220955948162707998449882174930691542977321601460587025718247750856481996215166325742342043307010701708 : Rat) / 16392248187964351004556050473588075779719260865427932158328715807133224576744443901214798649664763342433433217531612351933665)
def q11EdgeS003G035082F03LogH1 : Rat := ((1071923559229899225917321825121937404211198062506886667301395370026480113754341848726131438195733083 : Rat) / 3214444700863813031565207951037011921912535248849255655831361766076840951954139139609231776280652785)
def q11EdgeS003G035082F03LogH2 : Rat := ((126129484860449284674603983334983749566421720716754167217655539756329260128 : Rat) / 630337865583195216727762245249733433142025351918035320262920454801420299265)
def q11EdgeS003G035082F03LogH3 : Rat := ((3533499018003435031186187680449053677323535260455 : Rat) / 24721272988843484667673806425639075003002150843037)
def q11EdgeS003G035082F03LogH4 : Rat := ((692921973847776337449108 : Rat) / 6232793490623128878486851)
def q11EdgeS003G035082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082F03LogP1 : Rat := ((3504274006858158555121 : Rat) / 5099558310509832718761969)
def q11EdgeS003G035082F03LogP2 : Rat := ((12279936315141733472210513075179362395324641 : Rat) / 26005494962289899455604913252945000977184080756961)
def q11EdgeS003G035082F03LogP3 : Rat := ((43032261635024733217627351240113619736132035468671681526288036561 : Rat) / 132616537953867045597269459390203657362348190923015223224146900880298816209)
def q11EdgeS003G035082F03LogP4 : Rat := ((150796835903936735249917934050499603115922342325368497755957586469218742799655781778881 : Rat) / 676285768233685339108524270218176534220559364043609631486598189746036667813727974826877334749955521)
def q11EdgeS003G035082F03LogP5 : Rat := ((528433432374620609220932214604251533631045375383566287816651675200723452795016598097985856134804198072199601 : Rat) / 3448758709675616704854649580157491267940935402856266246297729819163094001860519366229606988630768391524956079532624936380849)
def q11EdgeS003G035082F03LogP6 : Rat := ((1851775541425221525809031756725276185142374294487609860021757266083113455378541736957790569421830282285022117445755509232472706721 : Rat) / 17587146138869458600924285396845215479551278849947487095722416625108568628857770587808054905786246496738450502765272893814801442760210018966761131681)
theorem q11EdgeS003G035082F03LogH6_exact : hsum (q11EdgeS003G035082F03LogY ^ 2) 6 0 = q11EdgeS003G035082F03LogH6 := by
  have hBridge1 : q11EdgeS003G035082F03LogY = N3.frac (59196908761) (2258220164313) := rfl
  have hInt2 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59196908761 : Int) * (59196908761 : Int) * (5099558310509832718761969 : Int) = (3504274006858158555121 : Int) * 2258220164313 * 2258220164313 := rfl
  have hBridge6 : (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) = N3.frac (3504274006858158555121) (5099558310509832718761969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F03LogY ^ 2) = (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) := pow_two q11EdgeS003G035082F03LogY
  have hBridge8 : (q11EdgeS003G035082F03LogY ^ 2) = N3.frac (3504274006858158555121) (5099558310509832718761969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G035082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G035082F03LogH5_exact : hsum (q11EdgeS003G035082F03LogY ^ 2) 5 1 = q11EdgeS003G035082F03LogH5 := by
  have hBridge1 : q11EdgeS003G035082F03LogY = N3.frac (59196908761) (2258220164313) := rfl
  have hInt2 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59196908761 : Int) * (59196908761 : Int) * (5099558310509832718761969 : Int) = (3504274006858158555121 : Int) * 2258220164313 * 2258220164313 := rfl
  have hBridge6 : (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) = N3.frac (3504274006858158555121) (5099558310509832718761969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F03LogY ^ 2) = (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) := pow_two q11EdgeS003G035082F03LogY
  have hBridge8 : (q11EdgeS003G035082F03LogY ^ 2) = N3.frac (3504274006858158555121) (5099558310509832718761969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3504274006858158555121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5099558310509832718761969 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G035082F03LogY ^ 2) * q11EdgeS003G035082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082F03LogY ^ 2) * q11EdgeS003G035082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082F03LogY ^ 2) * q11EdgeS003G035082F03LogH6)) = q11EdgeS003G035082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F03LogY ^ 2) 5 0 q11EdgeS003G035082F03LogH6 q11EdgeS003G035082F03LogH5 q11EdgeS003G035082F03LogH6_exact hBridge32
theorem q11EdgeS003G035082F03LogH4_exact : hsum (q11EdgeS003G035082F03LogY ^ 2) 4 2 = q11EdgeS003G035082F03LogH4 := by
  have hBridge1 : q11EdgeS003G035082F03LogY = N3.frac (59196908761) (2258220164313) := rfl
  have hInt2 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59196908761 : Int) * (59196908761 : Int) * (5099558310509832718761969 : Int) = (3504274006858158555121 : Int) * 2258220164313 * 2258220164313 := rfl
  have hBridge6 : (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) = N3.frac (3504274006858158555121) (5099558310509832718761969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F03LogY ^ 2) = (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) := pow_two q11EdgeS003G035082F03LogY
  have hBridge8 : (q11EdgeS003G035082F03LogY ^ 2) = N3.frac (3504274006858158555121) (5099558310509832718761969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F03LogH4 = N3.frac (692921973847776337449108) (6232793490623128878486851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56095141415608159906381659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3504274006858158555121 : Int) * (1 : Int) * (56095141415608159906381659 : Int) = (3504274006858158555121 : Int) * 5099558310509832718761969 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G035082F03LogY ^ 2) * q11EdgeS003G035082F03LogH5) = N3.frac (3504274006858158555121) (56095141415608159906381659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56095141415608159906381659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6232793490623128878486851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56095141415608159906381659 + (3504274006858158555121 : Int) * 9) * (6232793490623128878486851 : Int) = (692921973847776337449108 : Int) * 9 * 56095141415608159906381659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082F03LogY ^ 2) * q11EdgeS003G035082F03LogH5)) = N3.frac (692921973847776337449108) (6232793490623128878486851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6232793490623128878486851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6232793490623128878486851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (692921973847776337449108 : Int) * 6232793490623128878486851 = (692921973847776337449108 : Int) * 6232793490623128878486851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082F03LogY ^ 2) * q11EdgeS003G035082F03LogH5)) = q11EdgeS003G035082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F03LogY ^ 2) 4 1 q11EdgeS003G035082F03LogH5 q11EdgeS003G035082F03LogH4 q11EdgeS003G035082F03LogH5_exact hBridge32
theorem q11EdgeS003G035082F03LogH3_exact : hsum (q11EdgeS003G035082F03LogY ^ 2) 3 3 = q11EdgeS003G035082F03LogH3 := by
  have hBridge1 : q11EdgeS003G035082F03LogY = N3.frac (59196908761) (2258220164313) := rfl
  have hInt2 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59196908761 : Int) * (59196908761 : Int) * (5099558310509832718761969 : Int) = (3504274006858158555121 : Int) * 2258220164313 * 2258220164313 := rfl
  have hBridge6 : (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) = N3.frac (3504274006858158555121) (5099558310509832718761969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F03LogY ^ 2) = (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) := pow_two q11EdgeS003G035082F03LogY
  have hBridge8 : (q11EdgeS003G035082F03LogY ^ 2) = N3.frac (3504274006858158555121) (5099558310509832718761969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F03LogH3 = N3.frac (3533499018003435031186187680449053677323535260455) (24721272988843484667673806425639075003002150843037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F03LogH4 = N3.frac (692921973847776337449108) (6232793490623128878486851) := rfl
  have hInt19 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6232793490623128878486851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3531610426977640666810543775091296429000307263291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3504274006858158555121 : Int) * (692921973847776337449108 : Int) * (3531610426977640666810543775091296429000307263291 : Int) = (269798717970623482234843622536749760461142452 : Int) * 5099558310509832718761969 * 6232793490623128878486851 := rfl
  have hBridge23 : ((q11EdgeS003G035082F03LogY ^ 2) * q11EdgeS003G035082F03LogH4) = N3.frac (269798717970623482234843622536749760461142452) (3531610426977640666810543775091296429000307263291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3531610426977640666810543775091296429000307263291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24721272988843484667673806425639075003002150843037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3531610426977640666810543775091296429000307263291 + (269798717970623482234843622536749760461142452 : Int) * 7) * (24721272988843484667673806425639075003002150843037 : Int) = (3533499018003435031186187680449053677323535260455 : Int) * 7 * 3531610426977640666810543775091296429000307263291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082F03LogY ^ 2) * q11EdgeS003G035082F03LogH4)) = N3.frac (3533499018003435031186187680449053677323535260455) (24721272988843484667673806425639075003002150843037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24721272988843484667673806425639075003002150843037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24721272988843484667673806425639075003002150843037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3533499018003435031186187680449053677323535260455 : Int) * 24721272988843484667673806425639075003002150843037 = (3533499018003435031186187680449053677323535260455 : Int) * 24721272988843484667673806425639075003002150843037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082F03LogY ^ 2) * q11EdgeS003G035082F03LogH4)) = q11EdgeS003G035082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F03LogY ^ 2) 3 2 q11EdgeS003G035082F03LogH4 q11EdgeS003G035082F03LogH3 q11EdgeS003G035082F03LogH4_exact hBridge32
theorem q11EdgeS003G035082F03LogH2_exact : hsum (q11EdgeS003G035082F03LogY ^ 2) 2 4 = q11EdgeS003G035082F03LogH2 := by
  have hBridge1 : q11EdgeS003G035082F03LogY = N3.frac (59196908761) (2258220164313) := rfl
  have hInt2 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59196908761 : Int) * (59196908761 : Int) * (5099558310509832718761969 : Int) = (3504274006858158555121 : Int) * 2258220164313 * 2258220164313 := rfl
  have hBridge6 : (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) = N3.frac (3504274006858158555121) (5099558310509832718761969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F03LogY ^ 2) = (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) := pow_two q11EdgeS003G035082F03LogY
  have hBridge8 : (q11EdgeS003G035082F03LogY ^ 2) = N3.frac (3504274006858158555121) (5099558310509832718761969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F03LogH2 = N3.frac (126129484860449284674603983334983749566421720716754167217655539756329260128) (630337865583195216727762245249733433142025351918035320262920454801420299265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F03LogH3 = N3.frac (3533499018003435031186187680449053677323535260455) (24721272988843484667673806425639075003002150843037) := rfl
  have hInt19 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24721272988843484667673806425639075003002150843037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126067573116639043345552449049946686628405070383607064052584090960284059853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3504274006858158555121 : Int) * (3533499018003435031186187680449053677323535260455 : Int) * (126067573116639043345552449049946686628405070383607064052584090960284059853 : Int) = (12382348762048265810306857007412587603330066629420633014289759209040055 : Int) * 5099558310509832718761969 * 24721272988843484667673806425639075003002150843037 := rfl
  have hBridge23 : ((q11EdgeS003G035082F03LogY ^ 2) * q11EdgeS003G035082F03LogH3) = N3.frac (12382348762048265810306857007412587603330066629420633014289759209040055) (126067573116639043345552449049946686628405070383607064052584090960284059853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126067573116639043345552449049946686628405070383607064052584090960284059853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (630337865583195216727762245249733433142025351918035320262920454801420299265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126067573116639043345552449049946686628405070383607064052584090960284059853 + (12382348762048265810306857007412587603330066629420633014289759209040055 : Int) * 5) * (630337865583195216727762245249733433142025351918035320262920454801420299265 : Int) = (126129484860449284674603983334983749566421720716754167217655539756329260128 : Int) * 5 * 126067573116639043345552449049946686628405070383607064052584090960284059853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082F03LogY ^ 2) * q11EdgeS003G035082F03LogH3)) = N3.frac (126129484860449284674603983334983749566421720716754167217655539756329260128) (630337865583195216727762245249733433142025351918035320262920454801420299265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (630337865583195216727762245249733433142025351918035320262920454801420299265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (630337865583195216727762245249733433142025351918035320262920454801420299265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126129484860449284674603983334983749566421720716754167217655539756329260128 : Int) * 630337865583195216727762245249733433142025351918035320262920454801420299265 = (126129484860449284674603983334983749566421720716754167217655539756329260128 : Int) * 630337865583195216727762245249733433142025351918035320262920454801420299265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082F03LogY ^ 2) * q11EdgeS003G035082F03LogH3)) = q11EdgeS003G035082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F03LogY ^ 2) 2 3 q11EdgeS003G035082F03LogH3 q11EdgeS003G035082F03LogH2 q11EdgeS003G035082F03LogH3_exact hBridge32
theorem q11EdgeS003G035082F03LogH1_exact : hsum (q11EdgeS003G035082F03LogY ^ 2) 1 5 = q11EdgeS003G035082F03LogH1 := by
  have hBridge1 : q11EdgeS003G035082F03LogY = N3.frac (59196908761) (2258220164313) := rfl
  have hInt2 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59196908761 : Int) * (59196908761 : Int) * (5099558310509832718761969 : Int) = (3504274006858158555121 : Int) * 2258220164313 * 2258220164313 := rfl
  have hBridge6 : (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) = N3.frac (3504274006858158555121) (5099558310509832718761969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F03LogY ^ 2) = (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) := pow_two q11EdgeS003G035082F03LogY
  have hBridge8 : (q11EdgeS003G035082F03LogY ^ 2) = N3.frac (3504274006858158555121) (5099558310509832718761969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F03LogH1 = N3.frac (1071923559229899225917321825121937404211198062506886667301395370026480113754341848726131438195733083) (3214444700863813031565207951037011921912535248849255655831361766076840951954139139609231776280652785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F03LogH2 = N3.frac (126129484860449284674603983334983749566421720716754167217655539756329260128) (630337865583195216727762245249733433142025351918035320262920454801420299265) := rfl
  have hInt19 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (630337865583195216727762245249733433142025351918035320262920454801420299265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3214444700863813031565207951037011921912535248849255655831361766076840951954139139609231776280652785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3504274006858158555121 : Int) * (126129484860449284674603983334983749566421720716754167217655539756329260128 : Int) * (3214444700863813031565207951037011921912535248849255655831361766076840951954139139609231776280652785 : Int) = (441992275294882062252508109600096907019646223801448690941448000866463102962135523054179435515488 : Int) * 5099558310509832718761969 * 630337865583195216727762245249733433142025351918035320262920454801420299265 := rfl
  have hBridge23 : ((q11EdgeS003G035082F03LogY ^ 2) * q11EdgeS003G035082F03LogH2) = N3.frac (441992275294882062252508109600096907019646223801448690941448000866463102962135523054179435515488) (3214444700863813031565207951037011921912535248849255655831361766076840951954139139609231776280652785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3214444700863813031565207951037011921912535248849255655831361766076840951954139139609231776280652785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3214444700863813031565207951037011921912535248849255655831361766076840951954139139609231776280652785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3214444700863813031565207951037011921912535248849255655831361766076840951954139139609231776280652785 + (441992275294882062252508109600096907019646223801448690941448000866463102962135523054179435515488 : Int) * 3) * (3214444700863813031565207951037011921912535248849255655831361766076840951954139139609231776280652785 : Int) = (1071923559229899225917321825121937404211198062506886667301395370026480113754341848726131438195733083 : Int) * 3 * 3214444700863813031565207951037011921912535248849255655831361766076840951954139139609231776280652785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082F03LogY ^ 2) * q11EdgeS003G035082F03LogH2)) = N3.frac (1071923559229899225917321825121937404211198062506886667301395370026480113754341848726131438195733083) (3214444700863813031565207951037011921912535248849255655831361766076840951954139139609231776280652785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3214444700863813031565207951037011921912535248849255655831361766076840951954139139609231776280652785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3214444700863813031565207951037011921912535248849255655831361766076840951954139139609231776280652785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1071923559229899225917321825121937404211198062506886667301395370026480113754341848726131438195733083 : Int) * 3214444700863813031565207951037011921912535248849255655831361766076840951954139139609231776280652785 = (1071923559229899225917321825121937404211198062506886667301395370026480113754341848726131438195733083 : Int) * 3214444700863813031565207951037011921912535248849255655831361766076840951954139139609231776280652785 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082F03LogY ^ 2) * q11EdgeS003G035082F03LogH2)) = q11EdgeS003G035082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F03LogY ^ 2) 1 4 q11EdgeS003G035082F03LogH2 q11EdgeS003G035082F03LogH1 q11EdgeS003G035082F03LogH2_exact hBridge32
theorem q11EdgeS003G035082F03LogH0_exact : hsum (q11EdgeS003G035082F03LogY ^ 2) 0 6 = q11EdgeS003G035082F03LogH0 := by
  have hBridge1 : q11EdgeS003G035082F03LogY = N3.frac (59196908761) (2258220164313) := rfl
  have hInt2 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59196908761 : Int) * (59196908761 : Int) * (5099558310509832718761969 : Int) = (3504274006858158555121 : Int) * 2258220164313 * 2258220164313 := rfl
  have hBridge6 : (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) = N3.frac (3504274006858158555121) (5099558310509832718761969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F03LogY ^ 2) = (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) := pow_two q11EdgeS003G035082F03LogY
  have hBridge8 : (q11EdgeS003G035082F03LogY ^ 2) = N3.frac (3504274006858158555121) (5099558310509832718761969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F03LogH0 = N3.frac (16396004501830299222164220955948162707998449882174930691542977321601460587025718247750856481996215166325742342043307010701708) (16392248187964351004556050473588075779719260865427932158328715807133224576744443901214798649664763342433433217531612351933665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F03LogH1 = N3.frac (1071923559229899225917321825121937404211198062506886667301395370026480113754341848726131438195733083) (3214444700863813031565207951037011921912535248849255655831361766076840951954139139609231776280652785) := rfl
  have hInt19 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3214444700863813031565207951037011921912535248849255655831361766076840951954139139609231776280652785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16392248187964351004556050473588075779719260865427932158328715807133224576744443901214798649664763342433433217531612351933665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3504274006858158555121 : Int) * (1071923559229899225917321825121937404211198062506886667301395370026480113754341848726131438195733083 : Int) * (16392248187964351004556050473588075779719260865427932158328715807133224576744443901214798649664763342433433217531612351933665 : Int) = (3756313865948217608170482360086928279189016746998533214261514468236010281274346536057832331451823892309124511694658768043 : Int) * 5099558310509832718761969 * 3214444700863813031565207951037011921912535248849255655831361766076840951954139139609231776280652785 := rfl
  have hBridge23 : ((q11EdgeS003G035082F03LogY ^ 2) * q11EdgeS003G035082F03LogH1) = N3.frac (3756313865948217608170482360086928279189016746998533214261514468236010281274346536057832331451823892309124511694658768043) (16392248187964351004556050473588075779719260865427932158328715807133224576744443901214798649664763342433433217531612351933665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16392248187964351004556050473588075779719260865427932158328715807133224576744443901214798649664763342433433217531612351933665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16392248187964351004556050473588075779719260865427932158328715807133224576744443901214798649664763342433433217531612351933665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16392248187964351004556050473588075779719260865427932158328715807133224576744443901214798649664763342433433217531612351933665 + (3756313865948217608170482360086928279189016746998533214261514468236010281274346536057832331451823892309124511694658768043 : Int) * 1) * (16392248187964351004556050473588075779719260865427932158328715807133224576744443901214798649664763342433433217531612351933665 : Int) = (16396004501830299222164220955948162707998449882174930691542977321601460587025718247750856481996215166325742342043307010701708 : Int) * 1 * 16392248187964351004556050473588075779719260865427932158328715807133224576744443901214798649664763342433433217531612351933665 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082F03LogY ^ 2) * q11EdgeS003G035082F03LogH1)) = N3.frac (16396004501830299222164220955948162707998449882174930691542977321601460587025718247750856481996215166325742342043307010701708) (16392248187964351004556050473588075779719260865427932158328715807133224576744443901214798649664763342433433217531612351933665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16392248187964351004556050473588075779719260865427932158328715807133224576744443901214798649664763342433433217531612351933665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16392248187964351004556050473588075779719260865427932158328715807133224576744443901214798649664763342433433217531612351933665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16396004501830299222164220955948162707998449882174930691542977321601460587025718247750856481996215166325742342043307010701708 : Int) * 16392248187964351004556050473588075779719260865427932158328715807133224576744443901214798649664763342433433217531612351933665 = (16396004501830299222164220955948162707998449882174930691542977321601460587025718247750856481996215166325742342043307010701708 : Int) * 16392248187964351004556050473588075779719260865427932158328715807133224576744443901214798649664763342433433217531612351933665 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082F03LogY ^ 2) * q11EdgeS003G035082F03LogH1)) = q11EdgeS003G035082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F03LogY ^ 2) 0 5 q11EdgeS003G035082F03LogH1 q11EdgeS003G035082F03LogH0 q11EdgeS003G035082F03LogH1_exact hBridge32
theorem q11EdgeS003G035082F03LogP0_exact : (q11EdgeS003G035082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G035082F03LogP0 := by
  have hBridge1 : q11EdgeS003G035082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G035082F03LogP1_exact : (q11EdgeS003G035082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G035082F03LogP1 := by
  have hBridge1 : q11EdgeS003G035082F03LogP1 = N3.frac (3504274006858158555121) (5099558310509832718761969) := rfl
  have hBridge2 : q11EdgeS003G035082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082F03LogY = N3.frac (59196908761) (2258220164313) := rfl
  have hInt4 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59196908761 : Int) * (59196908761 : Int) * (5099558310509832718761969 : Int) = (3504274006858158555121 : Int) * 2258220164313 * 2258220164313 := rfl
  have hBridge8 : (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) = N3.frac (3504274006858158555121) (5099558310509832718761969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F03LogY ^ 2) = (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) := pow_two q11EdgeS003G035082F03LogY
  have hBridge10 : (q11EdgeS003G035082F03LogY ^ 2) = N3.frac (3504274006858158555121) (5099558310509832718761969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3504274006858158555121 : Int) * (5099558310509832718761969 : Int) = (3504274006858158555121 : Int) * 1 * 5099558310509832718761969 := rfl
  have hBridge15 : (q11EdgeS003G035082F03LogP0 * (q11EdgeS003G035082F03LogY ^ 2)) = N3.frac (3504274006858158555121) (5099558310509832718761969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3504274006858158555121 : Int) * 5099558310509832718761969 = (3504274006858158555121 : Int) * 5099558310509832718761969 := rfl
  have hBridge19 : (q11EdgeS003G035082F03LogP0 * (q11EdgeS003G035082F03LogY ^ 2)) = q11EdgeS003G035082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F03LogY ^ 2) 0 q11EdgeS003G035082F03LogP0 q11EdgeS003G035082F03LogP1 q11EdgeS003G035082F03LogP0_exact hBridge19
theorem q11EdgeS003G035082F03LogP2_exact : (q11EdgeS003G035082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G035082F03LogP2 := by
  have hBridge1 : q11EdgeS003G035082F03LogP2 = N3.frac (12279936315141733472210513075179362395324641) (26005494962289899455604913252945000977184080756961) := rfl
  have hBridge2 : q11EdgeS003G035082F03LogP1 = N3.frac (3504274006858158555121) (5099558310509832718761969) := rfl
  have hBridge3 : q11EdgeS003G035082F03LogY = N3.frac (59196908761) (2258220164313) := rfl
  have hInt4 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59196908761 : Int) * (59196908761 : Int) * (5099558310509832718761969 : Int) = (3504274006858158555121 : Int) * 2258220164313 * 2258220164313 := rfl
  have hBridge8 : (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) = N3.frac (3504274006858158555121) (5099558310509832718761969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F03LogY ^ 2) = (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) := pow_two q11EdgeS003G035082F03LogY
  have hBridge10 : (q11EdgeS003G035082F03LogY ^ 2) = N3.frac (3504274006858158555121) (5099558310509832718761969) := hBridge9.trans hBridge8
  have hInt11 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26005494962289899455604913252945000977184080756961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3504274006858158555121 : Int) * (3504274006858158555121 : Int) * (26005494962289899455604913252945000977184080756961 : Int) = (12279936315141733472210513075179362395324641 : Int) * 5099558310509832718761969 * 5099558310509832718761969 := rfl
  have hBridge15 : (q11EdgeS003G035082F03LogP1 * (q11EdgeS003G035082F03LogY ^ 2)) = N3.frac (12279936315141733472210513075179362395324641) (26005494962289899455604913252945000977184080756961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26005494962289899455604913252945000977184080756961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26005494962289899455604913252945000977184080756961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12279936315141733472210513075179362395324641 : Int) * 26005494962289899455604913252945000977184080756961 = (12279936315141733472210513075179362395324641 : Int) * 26005494962289899455604913252945000977184080756961 := rfl
  have hBridge19 : (q11EdgeS003G035082F03LogP1 * (q11EdgeS003G035082F03LogY ^ 2)) = q11EdgeS003G035082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F03LogY ^ 2) 1 q11EdgeS003G035082F03LogP1 q11EdgeS003G035082F03LogP2 q11EdgeS003G035082F03LogP1_exact hBridge19
theorem q11EdgeS003G035082F03LogP3_exact : (q11EdgeS003G035082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G035082F03LogP3 := by
  have hBridge1 : q11EdgeS003G035082F03LogP3 = N3.frac (43032261635024733217627351240113619736132035468671681526288036561) (132616537953867045597269459390203657362348190923015223224146900880298816209) := rfl
  have hBridge2 : q11EdgeS003G035082F03LogP2 = N3.frac (12279936315141733472210513075179362395324641) (26005494962289899455604913252945000977184080756961) := rfl
  have hBridge3 : q11EdgeS003G035082F03LogY = N3.frac (59196908761) (2258220164313) := rfl
  have hInt4 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59196908761 : Int) * (59196908761 : Int) * (5099558310509832718761969 : Int) = (3504274006858158555121 : Int) * 2258220164313 * 2258220164313 := rfl
  have hBridge8 : (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) = N3.frac (3504274006858158555121) (5099558310509832718761969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F03LogY ^ 2) = (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) := pow_two q11EdgeS003G035082F03LogY
  have hBridge10 : (q11EdgeS003G035082F03LogY ^ 2) = N3.frac (3504274006858158555121) (5099558310509832718761969) := hBridge9.trans hBridge8
  have hInt11 : (26005494962289899455604913252945000977184080756961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132616537953867045597269459390203657362348190923015223224146900880298816209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12279936315141733472210513075179362395324641 : Int) * (3504274006858158555121 : Int) * (132616537953867045597269459390203657362348190923015223224146900880298816209 : Int) = (43032261635024733217627351240113619736132035468671681526288036561 : Int) * 26005494962289899455604913252945000977184080756961 * 5099558310509832718761969 := rfl
  have hBridge15 : (q11EdgeS003G035082F03LogP2 * (q11EdgeS003G035082F03LogY ^ 2)) = N3.frac (43032261635024733217627351240113619736132035468671681526288036561) (132616537953867045597269459390203657362348190923015223224146900880298816209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132616537953867045597269459390203657362348190923015223224146900880298816209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (132616537953867045597269459390203657362348190923015223224146900880298816209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43032261635024733217627351240113619736132035468671681526288036561 : Int) * 132616537953867045597269459390203657362348190923015223224146900880298816209 = (43032261635024733217627351240113619736132035468671681526288036561 : Int) * 132616537953867045597269459390203657362348190923015223224146900880298816209 := rfl
  have hBridge19 : (q11EdgeS003G035082F03LogP2 * (q11EdgeS003G035082F03LogY ^ 2)) = q11EdgeS003G035082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F03LogY ^ 2) 2 q11EdgeS003G035082F03LogP2 q11EdgeS003G035082F03LogP3 q11EdgeS003G035082F03LogP2_exact hBridge19
theorem q11EdgeS003G035082F03LogP4_exact : (q11EdgeS003G035082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G035082F03LogP4 := by
  have hBridge1 : q11EdgeS003G035082F03LogP4 = N3.frac (150796835903936735249917934050499603115922342325368497755957586469218742799655781778881) (676285768233685339108524270218176534220559364043609631486598189746036667813727974826877334749955521) := rfl
  have hBridge2 : q11EdgeS003G035082F03LogP3 = N3.frac (43032261635024733217627351240113619736132035468671681526288036561) (132616537953867045597269459390203657362348190923015223224146900880298816209) := rfl
  have hBridge3 : q11EdgeS003G035082F03LogY = N3.frac (59196908761) (2258220164313) := rfl
  have hInt4 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59196908761 : Int) * (59196908761 : Int) * (5099558310509832718761969 : Int) = (3504274006858158555121 : Int) * 2258220164313 * 2258220164313 := rfl
  have hBridge8 : (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) = N3.frac (3504274006858158555121) (5099558310509832718761969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F03LogY ^ 2) = (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) := pow_two q11EdgeS003G035082F03LogY
  have hBridge10 : (q11EdgeS003G035082F03LogY ^ 2) = N3.frac (3504274006858158555121) (5099558310509832718761969) := hBridge9.trans hBridge8
  have hInt11 : (132616537953867045597269459390203657362348190923015223224146900880298816209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (676285768233685339108524270218176534220559364043609631486598189746036667813727974826877334749955521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43032261635024733217627351240113619736132035468671681526288036561 : Int) * (3504274006858158555121 : Int) * (676285768233685339108524270218176534220559364043609631486598189746036667813727974826877334749955521 : Int) = (150796835903936735249917934050499603115922342325368497755957586469218742799655781778881 : Int) * 132616537953867045597269459390203657362348190923015223224146900880298816209 * 5099558310509832718761969 := rfl
  have hBridge15 : (q11EdgeS003G035082F03LogP3 * (q11EdgeS003G035082F03LogY ^ 2)) = N3.frac (150796835903936735249917934050499603115922342325368497755957586469218742799655781778881) (676285768233685339108524270218176534220559364043609631486598189746036667813727974826877334749955521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (676285768233685339108524270218176534220559364043609631486598189746036667813727974826877334749955521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (676285768233685339108524270218176534220559364043609631486598189746036667813727974826877334749955521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (150796835903936735249917934050499603115922342325368497755957586469218742799655781778881 : Int) * 676285768233685339108524270218176534220559364043609631486598189746036667813727974826877334749955521 = (150796835903936735249917934050499603115922342325368497755957586469218742799655781778881 : Int) * 676285768233685339108524270218176534220559364043609631486598189746036667813727974826877334749955521 := rfl
  have hBridge19 : (q11EdgeS003G035082F03LogP3 * (q11EdgeS003G035082F03LogY ^ 2)) = q11EdgeS003G035082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F03LogY ^ 2) 3 q11EdgeS003G035082F03LogP3 q11EdgeS003G035082F03LogP4 q11EdgeS003G035082F03LogP3_exact hBridge19
theorem q11EdgeS003G035082F03LogP5_exact : (q11EdgeS003G035082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G035082F03LogP5 := by
  have hBridge1 : q11EdgeS003G035082F03LogP5 = N3.frac (528433432374620609220932214604251533631045375383566287816651675200723452795016598097985856134804198072199601) (3448758709675616704854649580157491267940935402856266246297729819163094001860519366229606988630768391524956079532624936380849) := rfl
  have hBridge2 : q11EdgeS003G035082F03LogP4 = N3.frac (150796835903936735249917934050499603115922342325368497755957586469218742799655781778881) (676285768233685339108524270218176534220559364043609631486598189746036667813727974826877334749955521) := rfl
  have hBridge3 : q11EdgeS003G035082F03LogY = N3.frac (59196908761) (2258220164313) := rfl
  have hInt4 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59196908761 : Int) * (59196908761 : Int) * (5099558310509832718761969 : Int) = (3504274006858158555121 : Int) * 2258220164313 * 2258220164313 := rfl
  have hBridge8 : (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) = N3.frac (3504274006858158555121) (5099558310509832718761969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F03LogY ^ 2) = (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) := pow_two q11EdgeS003G035082F03LogY
  have hBridge10 : (q11EdgeS003G035082F03LogY ^ 2) = N3.frac (3504274006858158555121) (5099558310509832718761969) := hBridge9.trans hBridge8
  have hInt11 : (676285768233685339108524270218176534220559364043609631486598189746036667813727974826877334749955521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3448758709675616704854649580157491267940935402856266246297729819163094001860519366229606988630768391524956079532624936380849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (150796835903936735249917934050499603115922342325368497755957586469218742799655781778881 : Int) * (3504274006858158555121 : Int) * (3448758709675616704854649580157491267940935402856266246297729819163094001860519366229606988630768391524956079532624936380849 : Int) = (528433432374620609220932214604251533631045375383566287816651675200723452795016598097985856134804198072199601 : Int) * 676285768233685339108524270218176534220559364043609631486598189746036667813727974826877334749955521 * 5099558310509832718761969 := rfl
  have hBridge15 : (q11EdgeS003G035082F03LogP4 * (q11EdgeS003G035082F03LogY ^ 2)) = N3.frac (528433432374620609220932214604251533631045375383566287816651675200723452795016598097985856134804198072199601) (3448758709675616704854649580157491267940935402856266246297729819163094001860519366229606988630768391524956079532624936380849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3448758709675616704854649580157491267940935402856266246297729819163094001860519366229606988630768391524956079532624936380849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3448758709675616704854649580157491267940935402856266246297729819163094001860519366229606988630768391524956079532624936380849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (528433432374620609220932214604251533631045375383566287816651675200723452795016598097985856134804198072199601 : Int) * 3448758709675616704854649580157491267940935402856266246297729819163094001860519366229606988630768391524956079532624936380849 = (528433432374620609220932214604251533631045375383566287816651675200723452795016598097985856134804198072199601 : Int) * 3448758709675616704854649580157491267940935402856266246297729819163094001860519366229606988630768391524956079532624936380849 := rfl
  have hBridge19 : (q11EdgeS003G035082F03LogP4 * (q11EdgeS003G035082F03LogY ^ 2)) = q11EdgeS003G035082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F03LogY ^ 2) 4 q11EdgeS003G035082F03LogP4 q11EdgeS003G035082F03LogP5 q11EdgeS003G035082F03LogP4_exact hBridge19
theorem q11EdgeS003G035082F03LogP6_exact : (q11EdgeS003G035082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G035082F03LogP6 := by
  have hBridge1 : q11EdgeS003G035082F03LogP6 = N3.frac (1851775541425221525809031756725276185142374294487609860021757266083113455378541736957790569421830282285022117445755509232472706721) (17587146138869458600924285396845215479551278849947487095722416625108568628857770587808054905786246496738450502765272893814801442760210018966761131681) := rfl
  have hBridge2 : q11EdgeS003G035082F03LogP5 = N3.frac (528433432374620609220932214604251533631045375383566287816651675200723452795016598097985856134804198072199601) (3448758709675616704854649580157491267940935402856266246297729819163094001860519366229606988630768391524956079532624936380849) := rfl
  have hBridge3 : q11EdgeS003G035082F03LogY = N3.frac (59196908761) (2258220164313) := rfl
  have hInt4 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59196908761 : Int) * (59196908761 : Int) * (5099558310509832718761969 : Int) = (3504274006858158555121 : Int) * 2258220164313 * 2258220164313 := rfl
  have hBridge8 : (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) = N3.frac (3504274006858158555121) (5099558310509832718761969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F03LogY ^ 2) = (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) := pow_two q11EdgeS003G035082F03LogY
  have hBridge10 : (q11EdgeS003G035082F03LogY ^ 2) = N3.frac (3504274006858158555121) (5099558310509832718761969) := hBridge9.trans hBridge8
  have hInt11 : (3448758709675616704854649580157491267940935402856266246297729819163094001860519366229606988630768391524956079532624936380849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17587146138869458600924285396845215479551278849947487095722416625108568628857770587808054905786246496738450502765272893814801442760210018966761131681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (528433432374620609220932214604251533631045375383566287816651675200723452795016598097985856134804198072199601 : Int) * (3504274006858158555121 : Int) * (17587146138869458600924285396845215479551278849947487095722416625108568628857770587808054905786246496738450502765272893814801442760210018966761131681 : Int) = (1851775541425221525809031756725276185142374294487609860021757266083113455378541736957790569421830282285022117445755509232472706721 : Int) * 3448758709675616704854649580157491267940935402856266246297729819163094001860519366229606988630768391524956079532624936380849 * 5099558310509832718761969 := rfl
  have hBridge15 : (q11EdgeS003G035082F03LogP5 * (q11EdgeS003G035082F03LogY ^ 2)) = N3.frac (1851775541425221525809031756725276185142374294487609860021757266083113455378541736957790569421830282285022117445755509232472706721) (17587146138869458600924285396845215479551278849947487095722416625108568628857770587808054905786246496738450502765272893814801442760210018966761131681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17587146138869458600924285396845215479551278849947487095722416625108568628857770587808054905786246496738450502765272893814801442760210018966761131681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17587146138869458600924285396845215479551278849947487095722416625108568628857770587808054905786246496738450502765272893814801442760210018966761131681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1851775541425221525809031756725276185142374294487609860021757266083113455378541736957790569421830282285022117445755509232472706721 : Int) * 17587146138869458600924285396845215479551278849947487095722416625108568628857770587808054905786246496738450502765272893814801442760210018966761131681 = (1851775541425221525809031756725276185142374294487609860021757266083113455378541736957790569421830282285022117445755509232472706721 : Int) * 17587146138869458600924285396845215479551278849947487095722416625108568628857770587808054905786246496738450502765272893814801442760210018966761131681 := rfl
  have hBridge19 : (q11EdgeS003G035082F03LogP5 * (q11EdgeS003G035082F03LogY ^ 2)) = q11EdgeS003G035082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F03LogY ^ 2) 5 q11EdgeS003G035082F03LogP5 q11EdgeS003G035082F03LogP6 q11EdgeS003G035082F03LogP5_exact hBridge19
def q11EdgeS003G035082F03LogPositive : QI := ⟨((1934137628183 : Rat) / 549755813888), ((241767203523 : Rat) / 68719476736)⟩
theorem q11EdgeS003G035082F03LogPositive_exact : logPos q11EdgeS003G035082F03LogArgument q11EdgeS003G035082F03LogK = q11EdgeS003G035082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G035082F03LogArgument q11EdgeS003G035082F03LogK q11EdgeS003G035082F03LogDown q11EdgeS003G035082F03LogUp q11EdgeS003G035082F03LogY q11EdgeS003G035082F03LogH0 q11EdgeS003G035082F03LogP6 q11EdgeS003G035082F03LogPositive
    q11EdgeS003G035082F03LogDown_exact q11EdgeS003G035082F03LogUp_exact q11EdgeS003G035082F03LogY_exact q11EdgeS003G035082F03LogH0_exact q11EdgeS003G035082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F03LogDown = N3.frac (1158708536537) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G035082F03LogUp = N3.frac (579354268269) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G035082F03LogY = N3.frac (59196908761) (2258220164313) := rfl
  have hBridge7 : q11EdgeS003G035082F03LogH0 = N3.frac (16396004501830299222164220955948162707998449882174930691542977321601460587025718247750856481996215166325742342043307010701708) (16392248187964351004556050473588075779719260865427932158328715807133224576744443901214798649664763342433433217531612351933665) := rfl
  have hBridge8 : q11EdgeS003G035082F03LogP6 = N3.frac (1851775541425221525809031756725276185142374294487609860021757266083113455378541736957790569421830282285022117445755509232472706721) (17587146138869458600924285396845215479551278849947487095722416625108568628857770587808054905786246496738450502765272893814801442760210018966761131681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1158708536537 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1158708536536 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G035082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2258220164313 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2258220164312 rfl
  have hInt15 : (0 : Int) * 2258220164313 ≤ (59196908761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59196908761 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G035082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16392248187964351004556050473588075779719260865427932158328715807133224576744443901214798649664763342433433217531612351933665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37017305396484333234494970912084385953955124864537575539640889341450670821177367985211093346953172397516286645758949917655461359576297145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59196908761 : Int) * (16396004501830299222164220955948162707998449882174930691542977321601460587025718247750856481996215166325742342043307010701708 : Int) * (37017305396484333234494970912084385953955124864537575539640889341450670821177367985211093346953172397516286645758949917655461359576297145 : Int) = (970592782539793480559784656887907588070966922604540572388768262817133816774498943472600244624335388348309409027532099423220659062863788 : Int) * 2258220164313 * 16392248187964351004556050473588075779719260865427932158328715807133224576744443901214798649664763342433433217531612351933665 := rfl
  have hBridge21 : (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogH0) = N3.frac (970592782539793480559784656887907588070966922604540572388768262817133816774498943472600244624335388348309409027532099423220659062863788) (37017305396484333234494970912084385953955124864537575539640889341450670821177367985211093346953172397516286645758949917655461359576297145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (37017305396484333234494970912084385953955124864537575539640889341450670821177367985211093346953172397516286645758949917655461359576297145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37017305396484333234494970912084385953955124864537575539640889341450670821177367985211093346953172397516286645758949917655461359576297145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (970592782539793480559784656887907588070966922604540572388768262817133816774498943472600244624335388348309409027532099423220659062863788 : Int) * (37017305396484333234494970912084385953955124864537575539640889341450670821177367985211093346953172397516286645758949917655461359576297145 : Int) = (1941185565079586961119569313775815176141933845209081144777536525634267633548997886945200489248670776696618818055064198846441318125727576 : Int) * 1 * 37017305396484333234494970912084385953955124864537575539640889341450670821177367985211093346953172397516286645758949917655461359576297145 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogH0)) = N3.frac (1941185565079586961119569313775815176141933845209081144777536525634267633548997886945200489248670776696618818055064198846441318125727576) (37017305396484333234494970912084385953955124864537575539640889341450670821177367985211093346953172397516286645758949917655461359576297145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17587146138869458600924285396845215479551278849947487095722416625108568628857770587808054905786246496738450502765272893814801442760210018966761131681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39715648043514532317836590862535908912060180016037695980723722830590114770523431810306764343849543298320224312939612015140745915461430933289508169270089649900153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59196908761 : Int) * (1851775541425221525809031756725276185142374294487609860021757266083113455378541736957790569421830282285022117445755509232472706721 : Int) * (39715648043514532317836590862535908912060180016037695980723722830590114770523431810306764343849543298320224312939612015140745915461430933289508169270089649900153 : Int) = (109619387771600214567530459612617722474399274905694786128671946355210867060854979919920790046210323742053328883303415246747779958185748482681 : Int) * 2258220164313 * 17587146138869458600924285396845215479551278849947487095722416625108568628857770587808054905786246496738450502765272893814801442760210018966761131681 := rfl
  have hBridge31 : (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogP6) = N3.frac (109619387771600214567530459612617722474399274905694786128671946355210867060854979919920790046210323742053328883303415246747779958185748482681) (39715648043514532317836590862535908912060180016037695980723722830590114770523431810306764343849543298320224312939612015140745915461430933289508169270089649900153) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2258220164313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (59196908761 : Int) * (59196908761 : Int) * (5099558310509832718761969 : Int) = (3504274006858158555121 : Int) * 2258220164313 * 2258220164313 := rfl
  have hBridge36 : (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) = N3.frac (3504274006858158555121) (5099558310509832718761969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G035082F03LogY ^ 2) = (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogY) := pow_two q11EdgeS003G035082F03LogY
  have hBridge38 : (q11EdgeS003G035082F03LogY ^ 2) = N3.frac (3504274006858158555121) (5099558310509832718761969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5099558310509832718761969 - (3504274006858158555121 : Int) * 1) * (5099558310509832718761969 : Int) = (5096054036502974560206848 : Int) * 1 * 5099558310509832718761969 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G035082F03LogY ^ 2)) = N3.frac (5096054036502974560206848) (5099558310509832718761969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39715648043514532317836590862535908912060180016037695980723722830590114770523431810306764343849543298320224312939612015140745915461430933289508169270089649900153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5099558310509832718761969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39688356559697671919150030872758578451060261291136713464662967439630527311860426075687549702517432692336673518075297981475400105123411987724620074476734540414976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5096054036502974560206848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (109619387771600214567530459612617722474399274905694786128671946355210867060854979919920790046210323742053328883303415246747779958185748482681 : Int) * 5099558310509832718761969 * (39688356559697671919150030872758578451060261291136713464662967439630527311860426075687549702517432692336673518075297981475400105123411987724620074476734540414976 : Int) = (109619387771600214567530459612617722474399274905694786128671946355210867060854979919920790046210323742053328883303415246747779958185748482681 : Int) * 39715648043514532317836590862535908912060180016037695980723722830590114770523431810306764343849543298320224312939612015140745915461430933289508169270089649900153 * (5096054036502974560206848 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogP6) / ((1 : Rat) - (q11EdgeS003G035082F03LogY ^ 2))) = N3.frac (109619387771600214567530459612617722474399274905694786128671946355210867060854979919920790046210323742053328883303415246747779958185748482681) (39688356559697671919150030872758578451060261291136713464662967439630527311860426075687549702517432692336673518075297981475400105123411987724620074476734540414976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39688356559697671919150030872758578451060261291136713464662967439630527311860426075687549702517432692336673518075297981475400105123411987724620074476734540414976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19844178279848835959575015436379289225530130645568356732331483719815263655930213037843774851258716346168336759037648990737700052561705993862310037238367270207488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (109619387771600214567530459612617722474399274905694786128671946355210867060854979919920790046210323742053328883303415246747779958185748482681 : Int) * (19844178279848835959575015436379289225530130645568356732331483719815263655930213037843774851258716346168336759037648990737700052561705993862310037238367270207488 : Int) = (109619387771600214567530459612617722474399274905694786128671946355210867060854979919920790046210323742053328883303415246747779958185748482681 : Int) * 1 * 39688356559697671919150030872758578451060261291136713464662967439630527311860426075687549702517432692336673518075297981475400105123411987724620074476734540414976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogP6) / ((1 : Rat) - (q11EdgeS003G035082F03LogY ^ 2)))) = N3.frac (109619387771600214567530459612617722474399274905694786128671946355210867060854979919920790046210323742053328883303415246747779958185748482681) (19844178279848835959575015436379289225530130645568356732331483719815263655930213037843774851258716346168336759037648990737700052561705993862310037238367270207488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G035082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G035082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G035082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G035082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((579354268269 : Int) * 1099511627776 - (1158708536537 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G035082F03LogUp - q11EdgeS003G035082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1158708536537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1158708536537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1158708536537 : Int) = (1 : Int) * 1099511627776 * (1158708536537 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G035082F03LogUp - q11EdgeS003G035082F03LogDown) / q11EdgeS003G035082F03LogDown) = N3.frac (1) (1158708536537) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (37017305396484333234494970912084385953955124864537575539640889341450670821177367985211093346953172397516286645758949917655461359576297145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19844178279848835959575015436379289225530130645568356732331483719815263655930213037843774851258716346168336759037648990737700052561705993862310037238367270207488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7640008637741801844436380943006026351829100298543817341947621232128876507533132019569853317734605793274809652229494861434014520236256807636989364336771399029882880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1941185565079586961119569313775815176141933845209081144777536525634267633548997886945200489248670776696618818055064198846441318125727576 : Int) * 19844178279848835959575015436379289225530130645568356732331483719815263655930213037843774851258716346168336759037648990737700052561705993862310037238367270207488 - (109619387771600214567530459612617722474399274905694786128671946355210867060854979919920790046210323742053328883303415246747779958185748482681 : Int) * 37017305396484333234494970912084385953955124864537575539640889341450670821177367985211093346953172397516286645758949917655461359576297145) * (7640008637741801844436380943006026351829100298543817341947621232128876507533132019569853317734605793274809652229494861434014520236256807636989364336771399029882880 : Int) = (400641654648268038345033337274833760070152871354640100112365398538852275025689276462925813480904967701217156066387879211358159539310638461610032636699037668605959 : Int) * 37017305396484333234494970912084385953955124864537575539640889341450670821177367985211093346953172397516286645758949917655461359576297145 * 19844178279848835959575015436379289225530130645568356732331483719815263655930213037843774851258716346168336759037648990737700052561705993862310037238367270207488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogP6) / ((1 : Rat) - (q11EdgeS003G035082F03LogY ^ 2))))) = N3.frac (400641654648268038345033337274833760070152871354640100112365398538852275025689276462925813480904967701217156066387879211358159539310638461610032636699037668605959) (7640008637741801844436380943006026351829100298543817341947621232128876507533132019569853317734605793274809652229494861434014520236256807636989364336771399029882880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G035082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7640008637741801844436380943006026351829100298543817341947621232128876507533132019569853317734605793274809652229494861434014520236256807636989364336771399029882880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (145721600298725163353660220012779738461095815630794855917885231630876093054449692145726267199222675195213501972761056164436617283558975365390574728713443737600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((400641654648268038345033337274833760070152871354640100112365398538852275025689276462925813480904967701217156066387879211358159539310638461610032636699037668605959 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 7640008637741801844436380943006026351829100298543817341947621232128876507533132019569853317734605793274809652229494861434014520236256807636989364336771399029882880) * (145721600298725163353660220012779738461095815630794855917885231630876093054449692145726267199222675195213501972761056164436617283558975365390574728713443737600000000000000000000 : Int) = (512674215091134273993279333633743788518262000638421477089062435201188837719106636891971182153198108940558296308204334287564489056392409183870818538811886911757550413404669081771 : Int) * 7640008637741801844436380943006026351829100298543817341947621232128876507533132019569853317734605793274809652229494861434014520236256807636989364336771399029882880 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogP6) / ((1 : Rat) - (q11EdgeS003G035082F03LogY ^ 2))))) + ((q11EdgeS003G035082F03LogK : Rat) * L2.lo)) = N3.frac (512674215091134273993279333633743788518262000638421477089062435201188837719106636891971182153198108940558296308204334287564489056392409183870818538811886911757550413404669081771) (145721600298725163353660220012779738461095815630794855917885231630876093054449692145726267199222675195213501972761056164436617283558975365390574728713443737600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (37017305396484333234494970912084385953955124864537575539640889341450670821177367985211093346953172397516286645758949917655461359576297145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19844178279848835959575015436379289225530130645568356732331483719815263655930213037843774851258716346168336759037648990737700052561705993862310037238367270207488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7640008637741801844436380943006026351829100298543817341947621232128876507533132019569853317734605793274809652229494861434014520236256807636989364336771399029882880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1941185565079586961119569313775815176141933845209081144777536525634267633548997886945200489248670776696618818055064198846441318125727576 : Int) * 19844178279848835959575015436379289225530130645568356732331483719815263655930213037843774851258716346168336759037648990737700052561705993862310037238367270207488 + (109619387771600214567530459612617722474399274905694786128671946355210867060854979919920790046210323742053328883303415246747779958185748482681 : Int) * 37017305396484333234494970912084385953955124864537575539640889341450670821177367985211093346953172397516286645758949917655461359576297145) * (7640008637741801844436380943006026351829100298543817341947621232128876507533132019569853317734605793274809652229494861434014520236256807636989364336771399029882880 : Int) = (400641654648268038429440265858965925287151325256355746417652840216237260344766675156438181117763302239556164401969828492739222779454268201605823204502064000270329 : Int) * 37017305396484333234494970912084385953955124864537575539640889341450670821177367985211093346953172397516286645758949917655461359576297145 * 19844178279848835959575015436379289225530130645568356732331483719815263655930213037843774851258716346168336759037648990737700052561705993862310037238367270207488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogP6) / ((1 : Rat) - (q11EdgeS003G035082F03LogY ^ 2))))) = N3.frac (400641654648268038429440265858965925287151325256355746417652840216237260344766675156438181117763302239556164401969828492739222779454268201605823204502064000270329) (7640008637741801844436380943006026351829100298543817341947621232128876507533132019569853317734605793274809652229494861434014520236256807636989364336771399029882880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7640008637741801844436380943006026351829100298543817341947621232128876507533132019569853317734605793274809652229494861434014520236256807636989364336771399029882880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1158708536537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7640008637741801844436380943006026351829100298543817341947621232128876507533132019569853317734605793274809652229494861434014520236256807636989364336771399029882880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((400641654648268038429440265858965925287151325256355746417652840216237260344766675156438181117763302239556164401969828492739222779454268201605823204502064000270329 : Int) * 1158708536537 + (1 : Int) * 7640008637741801844436380943006026351829100298543817341947621232128876507533132019569853317734605793274809652229494861434014520236256807636989364336771399029882880) * (7640008637741801844436380943006026351829100298543817341947621232128876507533132019569853317734605793274809652229494861434014520236256807636989364336771399029882880 : Int) = (400641654654861593578844173183945261341246056539823420465513376887252613113164363106933760784532691635578913377049954641573831105417122633528471936671693063192569 : Int) * 7640008637741801844436380943006026351829100298543817341947621232128876507533132019569853317734605793274809652229494861434014520236256807636989364336771399029882880 * 1158708536537 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogP6) / ((1 : Rat) - (q11EdgeS003G035082F03LogY ^ 2))))) + ((q11EdgeS003G035082F03LogUp - q11EdgeS003G035082F03LogDown) / q11EdgeS003G035082F03LogDown)) = N3.frac (400641654654861593578844173183945261341246056539823420465513376887252613113164363106933760784532691635578913377049954641573831105417122633528471936671693063192569) (7640008637741801844436380943006026351829100298543817341947621232128876507533132019569853317734605793274809652229494861434014520236256807636989364336771399029882880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G035082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7640008637741801844436380943006026351829100298543817341947621232128876507533132019569853317734605793274809652229494861434014520236256807636989364336771399029882880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (145721600298725163353660220012779738461095815630794855917885231630876093054449692145726267199222675195213501972761056164436617283558975365390574728713443737600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((400641654654861593578844173183945261341246056539823420465513376887252613113164363106933760784532691635578913377049954641573831105417122633528471936671693063192569 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 7640008637741801844436380943006026351829100298543817341947621232128876507533132019569853317734605793274809652229494861434014520236256807636989364336771399029882880) * (145721600298725163353660220012779738461095815630794855917885231630876093054449692145726267199222675195213501972761056164436617283558975365390574728713443737600000000000000000000 : Int) = (512674215091260036079613769651692330359640691165387828638445474291176009365171646825531597990319946251963688457163210027550712655392461797683999689270297926939503020019427706709 : Int) * 7640008637741801844436380943006026351829100298543817341947621232128876507533132019569853317734605793274809652229494861434014520236256807636989364336771399029882880 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogP6) / ((1 : Rat) - (q11EdgeS003G035082F03LogY ^ 2))))) + ((q11EdgeS003G035082F03LogUp - q11EdgeS003G035082F03LogDown) / q11EdgeS003G035082F03LogDown)) + ((q11EdgeS003G035082F03LogK : Rat) * L2.hi)) = N3.frac (512674215091260036079613769651692330359640691165387828638445474291176009365171646825531597990319946251963688457163210027550712655392461797683999689270297926939503020019427706709) (145721600298725163353660220012779738461095815630794855917885231630876093054449692145726267199222675195213501972761056164436617283558975365390574728713443737600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (145721600298725163353660220012779738461095815630794855917885231630876093054449692145726267199222675195213501972761056164436617283558975365390574728713443737600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3868275256366 : Int) * 145721600298725163353660220012779738461095815630794855917885231630876093054449692145726267199222675195213501972761056164436617283558975365390574728713443737600000000000000000000 ≤ (512674215091134273993279333633743788518262000638421477089062435201188837719106636891971182153198108940558296308204334287564489056392409183870818538811886911757550413404669081771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21326329679327913506711322757504897894308201241801622261149869514590503557155073212542678753372760268157692791500262450834131531551393680498135989216694539349432296651458871296 rfl
  have hInt114 : (512674215091134273993279333633743788518262000638421477089062435201188837719106636891971182153198108940558296308204334287564489056392409183870818538811886911757550413404669081771 : Int) * 1099511627776 < ((3868275256366 : Int)+1) * 145721600298725163353660220012779738461095815630794855917885231630876093054449692145726267199222675195213501972761056164436617283558975365390574728713443737600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124395270619397249846948897255274840566787614388993233656735362116285589497294618933183588445849914927055809181260793713602485752007581684892438739496749198250567703348541128703 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogP6) / ((1 : Rat) - (q11EdgeS003G035082F03LogY ^ 2))))) + ((q11EdgeS003G035082F03LogK : Rat) * L2.lo))) = N3.frac (3868275256366) 1099511627776 := root129_rdn_cert (3868275256366 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (145721600298725163353660220012779738461095815630794855917885231630876093054449692145726267199222675195213501972761056164436617283558975365390574728713443737600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3868275256368 : Int)-1) * 145721600298725163353660220012779738461095815630794855917885231630876093054449692145726267199222675195213501972761056164436617283558975365390574728713443737600000000000000000000 < (512674215091260036079613769651692330359640691165387828638445474291176009365171646825531597990319946251963688457163210027550712655392461797683999689270297926939503020019427706709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13881605638684341370575894964653572777336800853011724700897477406966827669327809380097440653344216998328319373908447438050449571366727420395425153660610118828872947567305949183 rfl
  have hInt118 : (512674215091260036079613769651692330359640691165387828638445474291176009365171646825531597990319946251963688457163210027550712655392461797683999689270297926939503020019427706709 : Int) * 1099511627776 ≤ (3868275256368 : Int) * 145721600298725163353660220012779738461095815630794855917885231630876093054449692145726267199222675195213501972761056164436617283558975365390574728713443737600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131839994660040821983084325048126165683759014777783131216987754223909265385121882765628826545878458196885182598852608726386167712192247944995149575052833618771127052432694050816 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogP6) / ((1 : Rat) - (q11EdgeS003G035082F03LogY ^ 2))))) + ((q11EdgeS003G035082F03LogUp - q11EdgeS003G035082F03LogDown) / q11EdgeS003G035082F03LogDown)) + ((q11EdgeS003G035082F03LogK : Rat) * L2.hi))) = N3.frac (3868275256368) 1099511627776 := root129_rup_cert (3868275256368 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G035082F03LogPositive.lo = N3.frac (1934137628183) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G035082F03LogPositive.hi = N3.frac (241767203523) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3868275256366 : Int) * 549755813888 = (1934137628183 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogP6) / ((1 : Rat) - (q11EdgeS003G035082F03LogY ^ 2))))) + ((q11EdgeS003G035082F03LogK : Rat) * L2.lo))) = q11EdgeS003G035082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3868275256368 : Int) * 68719476736 = (241767203523 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082F03LogY * q11EdgeS003G035082F03LogP6) / ((1 : Rat) - (q11EdgeS003G035082F03LogY ^ 2))))) + ((q11EdgeS003G035082F03LogUp - q11EdgeS003G035082F03LogDown) / q11EdgeS003G035082F03LogDown)) + ((q11EdgeS003G035082F03LogK : Rat) * L2.hi))) = q11EdgeS003G035082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G035082F03LogValue : QI := ⟨((1934137628183 : Rat) / 549755813888), ((241767203523 : Rat) / 68719476736)⟩
theorem q11EdgeS003G035082F03LogValue_exact : logI q11EdgeS003G035082F03LogArgument = q11EdgeS003G035082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G035082F03LogArgument q11EdgeS003G035082F03LogK q11EdgeS003G035082F03LogPositive q11EdgeS003G035082F03LogValue q11EdgeS003G035082F03LogK_exact q11EdgeS003G035082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F03LogArgument = N3.frac (927699105424196050225806415109636820081642201) (27509505230580133188872563402957830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27509505230580133188872563402957830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27509505230580133188872563402957830024999999 rfl
  have hInt7 : (0 : Int) * 27509505230580133188872563402957830025000000 < (927699105424196050225806415109636820081642201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 927699105424196050225806415109636820081642200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G035082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082F03LogPositive.lo = N3.frac (1934137628183) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G035082F03LogPositive.hi = N3.frac (241767203523) (68719476736) := rfl
  have hBridge11 : q11EdgeS003G035082F03LogValue.lo = N3.frac (1934137628183) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G035082F03LogValue.hi = N3.frac (241767203523) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1934137628183 : Int) * 549755813888 = (1934137628183 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G035082F03LogPositive.lo = q11EdgeS003G035082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (241767203523 : Int) * 68719476736 = (241767203523 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS003G035082F03LogPositive.hi = q11EdgeS003G035082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G035082F03AtanMagnitude : Rat := ((10117511673281637563383 : Rat) / 844769744650000000000)
def q11EdgeS003G035082F03AtanReduced : Rat := ((844769744650000000000 : Rat) / 10117511673281637563383)
def q11EdgeS003G035082F03AtanRatio : Rat := ((844769744650000000000 : Rat) / 10117511673281637563383)
def q11EdgeS003G035082F03AtanDown : Rat := ((91804604435 : Rat) / 1099511627776)
def q11EdgeS003G035082F03AtanUp : Rat := ((22951151109 : Rat) / 274877906944)
def q11EdgeS003G035082F03AtanIndex : Nat := 0
theorem q11EdgeS003G035082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G035082F03AtanArgument = q11EdgeS003G035082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G035082F03AtanArgument = N3.frac (10117511673281637563383) (844769744650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (844769744650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844769744649999999999 rfl
  have hInt5 : (0 : Int) * 844769744650000000000 ≤ (10117511673281637563383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10117511673281637563383 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G035082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G035082F03AtanMagnitude = N3.frac (10117511673281637563383) (844769744650000000000) := rfl
  have hInt8 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10117511673281637563383 : Int) * 844769744650000000000 = (10117511673281637563383 : Int) * 844769744650000000000 := rfl
  have hBridge11 : q11EdgeS003G035082F03AtanArgument = q11EdgeS003G035082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G035082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G035082F03AtanMagnitude = q11EdgeS003G035082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G035082F03AtanMagnitude = N3.frac (10117511673281637563383) (844769744650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (844769744650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844769744649999999999 rfl
  have hInt5 : (1 : Int) * 844769744650000000000 < (10117511673281637563383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9272741928631637563382 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G035082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10117511673281637563383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10117511673281637563383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 844769744650000000000 * (10117511673281637563383 : Int) = (844769744650000000000 : Int) * 1 * (10117511673281637563383 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G035082F03AtanMagnitude) = N3.frac (844769744650000000000) (10117511673281637563383) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G035082F03AtanReduced = N3.frac (844769744650000000000) (10117511673281637563383) := rfl
  have hInt14 : (10117511673281637563383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10117511673281637563383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (844769744650000000000 : Int) * 10117511673281637563383 = (844769744650000000000 : Int) * 10117511673281637563383 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G035082F03AtanMagnitude) = q11EdgeS003G035082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G035082F03AtanIndex_exact : atIdx q11EdgeS003G035082F03AtanReduced = q11EdgeS003G035082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G035082F03AtanReduced = N3.frac (844769744650000000000) (10117511673281637563383) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10117511673281637563383 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10117511673281637563382 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (844769744650000000000 : Int) * 8 < (1 : Int) * 10117511673281637563383 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3359353716081637563382 rfl
  have hBridge13 : q11EdgeS003G035082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G035082F03AtanIndex]
theorem q11EdgeS003G035082F03AtanRatio_exact : (q11EdgeS003G035082F03AtanReduced - (q11EdgeS003G035082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G035082F03AtanReduced * ((q11EdgeS003G035082F03AtanIndex : Rat) / 4)) = q11EdgeS003G035082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G035082F03AtanReduced = N3.frac (844769744650000000000) (10117511673281637563383) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G035082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G035082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G035082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G035082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10117511673281637563383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10117511673281637563383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((844769744650000000000 : Int) * 1 - (0 : Int) * 10117511673281637563383) * (10117511673281637563383 : Int) = (844769744650000000000 : Int) * 10117511673281637563383 * 1 := rfl
  have hBridge16 : (q11EdgeS003G035082F03AtanReduced - ((q11EdgeS003G035082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (844769744650000000000) (10117511673281637563383) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10117511673281637563383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (844769744650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10117511673281637563383 * 1 := rfl
  have hBridge22 : (q11EdgeS003G035082F03AtanReduced * ((q11EdgeS003G035082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G035082F03AtanReduced * ((q11EdgeS003G035082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10117511673281637563383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10117511673281637563383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (844769744650000000000 : Int) * 1 * (10117511673281637563383 : Int) = (844769744650000000000 : Int) * 10117511673281637563383 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082F03AtanReduced - ((q11EdgeS003G035082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082F03AtanReduced * ((q11EdgeS003G035082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (844769744650000000000) (10117511673281637563383) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G035082F03AtanRatio = N3.frac (844769744650000000000) (10117511673281637563383) := rfl
  have hInt35 : (10117511673281637563383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10117511673281637563383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (844769744650000000000 : Int) * 10117511673281637563383 = (844769744650000000000 : Int) * 10117511673281637563383 := rfl
  have hBridge38 : ((q11EdgeS003G035082F03AtanReduced - ((q11EdgeS003G035082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082F03AtanReduced * ((q11EdgeS003G035082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G035082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G035082F03AtanDown_exact : rdn q11EdgeS003G035082F03AtanRatio = q11EdgeS003G035082F03AtanDown := by
  have hBridge1 : q11EdgeS003G035082F03AtanRatio = N3.frac (844769744650000000000) (10117511673281637563383) := rfl
  have hInt2 : 0 < (10117511673281637563383 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (91804604435 : Int) * 10117511673281637563383 ≤ (844769744650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3921672542986444596395 rfl
  have hInt4 : (844769744650000000000 : Int) * 1099511627776 < ((91804604435 : Int)+1) * 10117511673281637563383 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6195839130295192966987 rfl
  have hBridge5 : (rdn q11EdgeS003G035082F03AtanRatio) = N3.frac (91804604435) 1099511627776 := root129_rdn_cert (91804604435 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082F03AtanDown = N3.frac (91804604435) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91804604435 : Int) * 1099511627776 = (91804604435 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G035082F03AtanRatio) = q11EdgeS003G035082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G035082F03AtanUp_exact : rup q11EdgeS003G035082F03AtanRatio = q11EdgeS003G035082F03AtanUp := by
  have hBridge1 : q11EdgeS003G035082F03AtanRatio = N3.frac (844769744650000000000) (10117511673281637563383) := rfl
  have hInt2 : 0 < (10117511673281637563383 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((91804604436 : Int)-1) * 10117511673281637563383 < (844769744650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3921672542986444596394 rfl
  have hInt4 : (844769744650000000000 : Int) * 1099511627776 ≤ (91804604436 : Int) * 10117511673281637563383 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6195839130295192966988 rfl
  have hBridge5 : (rup q11EdgeS003G035082F03AtanRatio) = N3.frac (91804604436) 1099511627776 := root129_rup_cert (91804604436 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082F03AtanUp = N3.frac (22951151109) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91804604436 : Int) * 274877906944 = (22951151109 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G035082F03AtanRatio) = q11EdgeS003G035082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G035082F03AtanH0 : Rat := ((1785357947240945964468971180720858858450199638955290234294026222414303633890840020296081437386362566665148481560192693579593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G035082F03AtanH1 : Rat := ((491359315783523926503533837189515635721485995174224141585838791788342358558474997457563334725725471 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G035082F03AtanH2 : Rat := ((1218360646482599562919097288687992149699646849066691989202937271045927700893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G035082F03AtanH3 : Rat := ((143908589537609430978222030685145937676250763306799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G035082F03AtanH4 : Rat := ((13222331247201719526744911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G035082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082F03AtanP1 : Rat := ((8428085395466821669225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G035082F03AtanP2 : Rat := ((71032623433281131810147409408608015312100625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G035082F03AtanP3 : Rat := ((598669016159731031778728442404085060585287508124581048103665765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G035082F03AtanP4 : Rat := ((5045633591814319765499556196578945519787611059042034542035555559355108820425550125390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G035082F03AtanP5 : Rat := ((42525030786047071063095127508557173089506323850690241876872451974864994743582637160727721316795634617666015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G035082F03AtanP6 : Rat := ((358404590909660295264786175203629710756664150819133180662658749148579164248465718820133673137813885801744508457316340962617431640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G035082F03AtanH6_exact : hsum (-q11EdgeS003G035082F03AtanDown ^ 2) 6 0 = q11EdgeS003G035082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G035082F03AtanDown = N3.frac (91804604435) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91804604435 : Int) * (91804604435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8428085395466821669225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F03AtanDown ^ 2) = (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) := pow_two q11EdgeS003G035082F03AtanDown
  have hBridge8 : (q11EdgeS003G035082F03AtanDown ^ 2) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F03AtanDown ^ 2)) = N3.frac (-8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G035082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G035082F03AtanH5_exact : hsum (-q11EdgeS003G035082F03AtanDown ^ 2) 5 1 = q11EdgeS003G035082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G035082F03AtanDown = N3.frac (91804604435) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91804604435 : Int) * (91804604435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8428085395466821669225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F03AtanDown ^ 2) = (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) := pow_two q11EdgeS003G035082F03AtanDown
  have hBridge8 : (q11EdgeS003G035082F03AtanDown ^ 2) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F03AtanDown ^ 2)) = N3.frac (-8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8428085395466821669225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F03AtanDown ^ 2)) * q11EdgeS003G035082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082F03AtanDown ^ 2)) * q11EdgeS003G035082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082F03AtanDown ^ 2)) * q11EdgeS003G035082F03AtanH6)) = q11EdgeS003G035082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F03AtanDown ^ 2) 5 0 q11EdgeS003G035082F03AtanH6 q11EdgeS003G035082F03AtanH5 q11EdgeS003G035082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1628ada05d91194c : q11EdgeS003G035082F03AtanH4 = N3.frac (13222331247201719526744911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G035082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F03AtanH4_exact : hsum (-q11EdgeS003G035082F03AtanDown ^ 2) 4 2 = q11EdgeS003G035082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G035082F03AtanDown = N3.frac (91804604435) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91804604435 : Int) * (91804604435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8428085395466821669225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F03AtanDown ^ 2) = (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) := pow_two q11EdgeS003G035082F03AtanDown
  have hBridge8 : (q11EdgeS003G035082F03AtanDown ^ 2) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F03AtanDown ^ 2)) = N3.frac (-8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F03AtanH4 = N3.frac (13222331247201719526744911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1628ada05d91194c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8428085395466821669225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8428085395466821669225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F03AtanDown ^ 2)) * q11EdgeS003G035082F03AtanH5) = N3.frac (-8428085395466821669225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8428085395466821669225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13222331247201719526744911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082F03AtanDown ^ 2)) * q11EdgeS003G035082F03AtanH5)) = N3.frac (13222331247201719526744911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13222331247201719526744911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13222331247201719526744911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082F03AtanDown ^ 2)) * q11EdgeS003G035082F03AtanH5)) = q11EdgeS003G035082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F03AtanDown ^ 2) 4 1 q11EdgeS003G035082F03AtanH5 q11EdgeS003G035082F03AtanH4 q11EdgeS003G035082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_90422af602a5cc5d : q11EdgeS003G035082F03AtanH3 = N3.frac (143908589537609430978222030685145937676250763306799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G035082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F03AtanH3_exact : hsum (-q11EdgeS003G035082F03AtanDown ^ 2) 3 3 = q11EdgeS003G035082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G035082F03AtanDown = N3.frac (91804604435) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91804604435 : Int) * (91804604435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8428085395466821669225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F03AtanDown ^ 2) = (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) := pow_two q11EdgeS003G035082F03AtanDown
  have hBridge8 : (q11EdgeS003G035082F03AtanDown ^ 2) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F03AtanDown ^ 2)) = N3.frac (-8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F03AtanH3 = N3.frac (143908589537609430978222030685145937676250763306799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_90422af602a5cc5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F03AtanH4 = N3.frac (13222331247201719526744911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1628ada05d91194c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8428085395466821669225 : Int) * (13222331247201719526744911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-111438936878565417706109679109440181383794063975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F03AtanDown ^ 2)) * q11EdgeS003G035082F03AtanH4) = N3.frac (-111438936878565417706109679109440181383794063975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-111438936878565417706109679109440181383794063975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143908589537609430978222030685145937676250763306799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082F03AtanDown ^ 2)) * q11EdgeS003G035082F03AtanH4)) = N3.frac (143908589537609430978222030685145937676250763306799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143908589537609430978222030685145937676250763306799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143908589537609430978222030685145937676250763306799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082F03AtanDown ^ 2)) * q11EdgeS003G035082F03AtanH4)) = q11EdgeS003G035082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F03AtanDown ^ 2) 3 2 q11EdgeS003G035082F03AtanH4 q11EdgeS003G035082F03AtanH3 q11EdgeS003G035082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_97b2914dd9ba4c27 : q11EdgeS003G035082F03AtanH2 = N3.frac (1218360646482599562919097288687992149699646849066691989202937271045927700893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G035082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F03AtanH2_exact : hsum (-q11EdgeS003G035082F03AtanDown ^ 2) 2 4 = q11EdgeS003G035082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G035082F03AtanDown = N3.frac (91804604435) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91804604435 : Int) * (91804604435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8428085395466821669225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F03AtanDown ^ 2) = (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) := pow_two q11EdgeS003G035082F03AtanDown
  have hBridge8 : (q11EdgeS003G035082F03AtanDown ^ 2) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F03AtanDown ^ 2)) = N3.frac (-8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F03AtanH2 = N3.frac (1218360646482599562919097288687992149699646849066691989202937271045927700893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97b2914dd9ba4c27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F03AtanH3 = N3.frac (143908589537609430978222030685145937676250763306799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_90422af602a5cc5d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8428085395466821669225 : Int) * (143908589537609430978222030685145937676250763306799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1212873881764155496425575865370076353759898293622389755067165289971560775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F03AtanDown ^ 2)) * q11EdgeS003G035082F03AtanH3) = N3.frac (-1212873881764155496425575865370076353759898293622389755067165289971560775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1212873881764155496425575865370076353759898293622389755067165289971560775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218360646482599562919097288687992149699646849066691989202937271045927700893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082F03AtanDown ^ 2)) * q11EdgeS003G035082F03AtanH3)) = N3.frac (1218360646482599562919097288687992149699646849066691989202937271045927700893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218360646482599562919097288687992149699646849066691989202937271045927700893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218360646482599562919097288687992149699646849066691989202937271045927700893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082F03AtanDown ^ 2)) * q11EdgeS003G035082F03AtanH3)) = q11EdgeS003G035082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F03AtanDown ^ 2) 2 3 q11EdgeS003G035082F03AtanH3 q11EdgeS003G035082F03AtanH2 q11EdgeS003G035082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_34195b65d85548b2 : q11EdgeS003G035082F03AtanH1 = N3.frac (491359315783523926503533837189515635721485995174224141585838791788342358558474997457563334725725471) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G035082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F03AtanH1_exact : hsum (-q11EdgeS003G035082F03AtanDown ^ 2) 1 5 = q11EdgeS003G035082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G035082F03AtanDown = N3.frac (91804604435) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91804604435 : Int) * (91804604435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8428085395466821669225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F03AtanDown ^ 2) = (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) := pow_two q11EdgeS003G035082F03AtanDown
  have hBridge8 : (q11EdgeS003G035082F03AtanDown ^ 2) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F03AtanDown ^ 2)) = N3.frac (-8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F03AtanH1 = N3.frac (491359315783523926503533837189515635721485995174224141585838791788342358558474997457563334725725471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_34195b65d85548b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F03AtanH2 = N3.frac (1218360646482599562919097288687992149699646849066691989202937271045927700893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97b2914dd9ba4c27
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8428085395466821669225 : Int) * (1218360646482599562919097288687992149699646849066691989202937271045927700893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2053689514206302529716176935650902751738749490162648271927819618590398096852969597740907356623585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F03AtanDown ^ 2)) * q11EdgeS003G035082F03AtanH2) = N3.frac (-2053689514206302529716176935650902751738749490162648271927819618590398096852969597740907356623585) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2053689514206302529716176935650902751738749490162648271927819618590398096852969597740907356623585 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491359315783523926503533837189515635721485995174224141585838791788342358558474997457563334725725471 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082F03AtanDown ^ 2)) * q11EdgeS003G035082F03AtanH2)) = N3.frac (491359315783523926503533837189515635721485995174224141585838791788342358558474997457563334725725471) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491359315783523926503533837189515635721485995174224141585838791788342358558474997457563334725725471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491359315783523926503533837189515635721485995174224141585838791788342358558474997457563334725725471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082F03AtanDown ^ 2)) * q11EdgeS003G035082F03AtanH2)) = q11EdgeS003G035082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F03AtanDown ^ 2) 1 4 q11EdgeS003G035082F03AtanH2 q11EdgeS003G035082F03AtanH1 q11EdgeS003G035082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1f0099adf1e3cd62 : q11EdgeS003G035082F03AtanH0 = N3.frac (1785357947240945964468971180720858858450199638955290234294026222414303633890840020296081437386362566665148481560192693579593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G035082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F03AtanH0_exact : hsum (-q11EdgeS003G035082F03AtanDown ^ 2) 0 6 = q11EdgeS003G035082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G035082F03AtanDown = N3.frac (91804604435) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91804604435 : Int) * (91804604435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8428085395466821669225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F03AtanDown ^ 2) = (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) := pow_two q11EdgeS003G035082F03AtanDown
  have hBridge8 : (q11EdgeS003G035082F03AtanDown ^ 2) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F03AtanDown ^ 2)) = N3.frac (-8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F03AtanH0 = N3.frac (1785357947240945964468971180720858858450199638955290234294026222414303633890840020296081437386362566665148481560192693579593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f0099adf1e3cd62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F03AtanH1 = N3.frac (491359315783523926503533837189515635721485995174224141585838791788342358558474997457563334725725471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_34195b65d85548b2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8428085395466821669225 : Int) * (491359315783523926503533837189515635721485995174224141585838791788342358558474997457563334725725471 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-4141218273281688162580805477228370460286475475361660097620711668365168166830927582262792436772950519932416616921319329975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F03AtanDown ^ 2)) * q11EdgeS003G035082F03AtanH1) = N3.frac (-4141218273281688162580805477228370460286475475361660097620711668365168166830927582262792436772950519932416616921319329975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-4141218273281688162580805477228370460286475475361660097620711668365168166830927582262792436772950519932416616921319329975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1785357947240945964468971180720858858450199638955290234294026222414303633890840020296081437386362566665148481560192693579593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082F03AtanDown ^ 2)) * q11EdgeS003G035082F03AtanH1)) = N3.frac (1785357947240945964468971180720858858450199638955290234294026222414303633890840020296081437386362566665148481560192693579593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1785357947240945964468971180720858858450199638955290234294026222414303633890840020296081437386362566665148481560192693579593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1785357947240945964468971180720858858450199638955290234294026222414303633890840020296081437386362566665148481560192693579593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082F03AtanDown ^ 2)) * q11EdgeS003G035082F03AtanH1)) = q11EdgeS003G035082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F03AtanDown ^ 2) 0 5 q11EdgeS003G035082F03AtanH1 q11EdgeS003G035082F03AtanH0 q11EdgeS003G035082F03AtanH1_exact hBridge33
theorem q11EdgeS003G035082F03AtanP0_exact : (q11EdgeS003G035082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G035082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G035082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7ac53b186bc4fe72 : q11EdgeS003G035082F03AtanP1 = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G035082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F03AtanP1_exact : (q11EdgeS003G035082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G035082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G035082F03AtanP1 = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7ac53b186bc4fe72
  have hBridge2 : q11EdgeS003G035082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082F03AtanDown = N3.frac (91804604435) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91804604435 : Int) * (91804604435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8428085395466821669225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F03AtanDown ^ 2) = (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) := pow_two q11EdgeS003G035082F03AtanDown
  have hBridge10 : (q11EdgeS003G035082F03AtanDown ^ 2) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8428085395466821669225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8428085395466821669225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F03AtanP0 * (q11EdgeS003G035082F03AtanDown ^ 2)) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8428085395466821669225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8428085395466821669225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F03AtanP0 * (q11EdgeS003G035082F03AtanDown ^ 2)) = q11EdgeS003G035082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F03AtanDown ^ 2) 0 q11EdgeS003G035082F03AtanP0 q11EdgeS003G035082F03AtanP1 q11EdgeS003G035082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_373dfcf5ca1049ae : q11EdgeS003G035082F03AtanP2 = N3.frac (71032623433281131810147409408608015312100625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G035082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F03AtanP2_exact : (q11EdgeS003G035082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G035082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G035082F03AtanP2 = N3.frac (71032623433281131810147409408608015312100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_373dfcf5ca1049ae
  have hBridge2 : q11EdgeS003G035082F03AtanP1 = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7ac53b186bc4fe72
  have hBridge3 : q11EdgeS003G035082F03AtanDown = N3.frac (91804604435) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91804604435 : Int) * (91804604435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8428085395466821669225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F03AtanDown ^ 2) = (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) := pow_two q11EdgeS003G035082F03AtanDown
  have hBridge10 : (q11EdgeS003G035082F03AtanDown ^ 2) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8428085395466821669225 : Int) * (8428085395466821669225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (71032623433281131810147409408608015312100625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F03AtanP1 * (q11EdgeS003G035082F03AtanDown ^ 2)) = N3.frac (71032623433281131810147409408608015312100625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71032623433281131810147409408608015312100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (71032623433281131810147409408608015312100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F03AtanP1 * (q11EdgeS003G035082F03AtanDown ^ 2)) = q11EdgeS003G035082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F03AtanDown ^ 2) 1 q11EdgeS003G035082F03AtanP1 q11EdgeS003G035082F03AtanP2 q11EdgeS003G035082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b7e2083253f4630d : q11EdgeS003G035082F03AtanP3 = N3.frac (598669016159731031778728442404085060585287508124581048103665765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G035082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F03AtanP3_exact : (q11EdgeS003G035082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G035082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G035082F03AtanP3 = N3.frac (598669016159731031778728442404085060585287508124581048103665765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b7e2083253f4630d
  have hBridge2 : q11EdgeS003G035082F03AtanP2 = N3.frac (71032623433281131810147409408608015312100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_373dfcf5ca1049ae
  have hBridge3 : q11EdgeS003G035082F03AtanDown = N3.frac (91804604435) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91804604435 : Int) * (91804604435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8428085395466821669225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F03AtanDown ^ 2) = (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) := pow_two q11EdgeS003G035082F03AtanDown
  have hBridge10 : (q11EdgeS003G035082F03AtanDown ^ 2) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71032623433281131810147409408608015312100625 : Int) * (8428085395466821669225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (598669016159731031778728442404085060585287508124581048103665765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F03AtanP2 * (q11EdgeS003G035082F03AtanDown ^ 2)) = N3.frac (598669016159731031778728442404085060585287508124581048103665765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (598669016159731031778728442404085060585287508124581048103665765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (598669016159731031778728442404085060585287508124581048103665765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F03AtanP2 * (q11EdgeS003G035082F03AtanDown ^ 2)) = q11EdgeS003G035082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F03AtanDown ^ 2) 2 q11EdgeS003G035082F03AtanP2 q11EdgeS003G035082F03AtanP3 q11EdgeS003G035082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8b2dc5faace1c183 : q11EdgeS003G035082F03AtanP4 = N3.frac (5045633591814319765499556196578945519787611059042034542035555559355108820425550125390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G035082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F03AtanP4_exact : (q11EdgeS003G035082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G035082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G035082F03AtanP4 = N3.frac (5045633591814319765499556196578945519787611059042034542035555559355108820425550125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8b2dc5faace1c183
  have hBridge2 : q11EdgeS003G035082F03AtanP3 = N3.frac (598669016159731031778728442404085060585287508124581048103665765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b7e2083253f4630d
  have hBridge3 : q11EdgeS003G035082F03AtanDown = N3.frac (91804604435) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91804604435 : Int) * (91804604435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8428085395466821669225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F03AtanDown ^ 2) = (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) := pow_two q11EdgeS003G035082F03AtanDown
  have hBridge10 : (q11EdgeS003G035082F03AtanDown ^ 2) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (598669016159731031778728442404085060585287508124581048103665765625 : Int) * (8428085395466821669225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5045633591814319765499556196578945519787611059042034542035555559355108820425550125390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F03AtanP3 * (q11EdgeS003G035082F03AtanDown ^ 2)) = N3.frac (5045633591814319765499556196578945519787611059042034542035555559355108820425550125390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5045633591814319765499556196578945519787611059042034542035555559355108820425550125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5045633591814319765499556196578945519787611059042034542035555559355108820425550125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F03AtanP3 * (q11EdgeS003G035082F03AtanDown ^ 2)) = q11EdgeS003G035082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F03AtanDown ^ 2) 3 q11EdgeS003G035082F03AtanP3 q11EdgeS003G035082F03AtanP4 q11EdgeS003G035082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_64ece556a8a5b1bd : q11EdgeS003G035082F03AtanP5 = N3.frac (42525030786047071063095127508557173089506323850690241876872451974864994743582637160727721316795634617666015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G035082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F03AtanP5_exact : (q11EdgeS003G035082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G035082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G035082F03AtanP5 = N3.frac (42525030786047071063095127508557173089506323850690241876872451974864994743582637160727721316795634617666015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_64ece556a8a5b1bd
  have hBridge2 : q11EdgeS003G035082F03AtanP4 = N3.frac (5045633591814319765499556196578945519787611059042034542035555559355108820425550125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8b2dc5faace1c183
  have hBridge3 : q11EdgeS003G035082F03AtanDown = N3.frac (91804604435) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91804604435 : Int) * (91804604435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8428085395466821669225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F03AtanDown ^ 2) = (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) := pow_two q11EdgeS003G035082F03AtanDown
  have hBridge10 : (q11EdgeS003G035082F03AtanDown ^ 2) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5045633591814319765499556196578945519787611059042034542035555559355108820425550125390625 : Int) * (8428085395466821669225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (42525030786047071063095127508557173089506323850690241876872451974864994743582637160727721316795634617666015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F03AtanP4 * (q11EdgeS003G035082F03AtanDown ^ 2)) = N3.frac (42525030786047071063095127508557173089506323850690241876872451974864994743582637160727721316795634617666015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42525030786047071063095127508557173089506323850690241876872451974864994743582637160727721316795634617666015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (42525030786047071063095127508557173089506323850690241876872451974864994743582637160727721316795634617666015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F03AtanP4 * (q11EdgeS003G035082F03AtanDown ^ 2)) = q11EdgeS003G035082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F03AtanDown ^ 2) 4 q11EdgeS003G035082F03AtanP4 q11EdgeS003G035082F03AtanP5 q11EdgeS003G035082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7b5ec5bd777b338c : q11EdgeS003G035082F03AtanP6 = N3.frac (358404590909660295264786175203629710756664150819133180662658749148579164248465718820133673137813885801744508457316340962617431640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G035082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F03AtanP6_exact : (q11EdgeS003G035082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G035082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G035082F03AtanP6 = N3.frac (358404590909660295264786175203629710756664150819133180662658749148579164248465718820133673137813885801744508457316340962617431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7b5ec5bd777b338c
  have hBridge2 : q11EdgeS003G035082F03AtanP5 = N3.frac (42525030786047071063095127508557173089506323850690241876872451974864994743582637160727721316795634617666015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_64ece556a8a5b1bd
  have hBridge3 : q11EdgeS003G035082F03AtanDown = N3.frac (91804604435) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91804604435 : Int) * (91804604435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8428085395466821669225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F03AtanDown ^ 2) = (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanDown) := pow_two q11EdgeS003G035082F03AtanDown
  have hBridge10 : (q11EdgeS003G035082F03AtanDown ^ 2) = N3.frac (8428085395466821669225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42525030786047071063095127508557173089506323850690241876872451974864994743582637160727721316795634617666015625 : Int) * (8428085395466821669225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (358404590909660295264786175203629710756664150819133180662658749148579164248465718820133673137813885801744508457316340962617431640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F03AtanP5 * (q11EdgeS003G035082F03AtanDown ^ 2)) = N3.frac (358404590909660295264786175203629710756664150819133180662658749148579164248465718820133673137813885801744508457316340962617431640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (358404590909660295264786175203629710756664150819133180662658749148579164248465718820133673137813885801744508457316340962617431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (358404590909660295264786175203629710756664150819133180662658749148579164248465718820133673137813885801744508457316340962617431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F03AtanP5 * (q11EdgeS003G035082F03AtanDown ^ 2)) = q11EdgeS003G035082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F03AtanDown ^ 2) 5 q11EdgeS003G035082F03AtanP5 q11EdgeS003G035082F03AtanP6 q11EdgeS003G035082F03AtanP5_exact hBridge19
def q11EdgeS003G035082F03AtanSeries : QI := ⟨((2575922367185302394478189846365074038400687014252163351095040326850025066336959588760556375976684547134467844029043485978469230832501712714919153959719833737665 : Rat) / (9009 * 2 ^ 520)), ((2575922367213471830991677483390865482315675253702657181179740900592307333212034957159241177467417894082158712653613344473502537508293339794895390600489026151999 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G035082F03AtanShifted : QI := ⟨((2575922367185302394478189846365074038400687014252163351095040326850025066336959588760556375976684547134467844029043485978469230832501712714919153959719833737665 : Rat) / (9009 * 2 ^ 520)), ((2575922367213471830991677483390865482315675253702657181179740900592307333212034957159241177467417894082158712653613344473502537508293339794895390600489026151999 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G035082F03AtanPositive : QI := ⟨((4386615495425311682385920869872504293673591483202010198931478269706137187664100693036289406105355860220225197443145396058568809714461778979521093274307943457450741423235843057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4386615495427998129211720815925635692944666550741015908467139149822576993930710092036284751968584377312130907485275624931774897098600482774488488734006888552951944822148905999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G035082F03AtanValue : QI := ⟨((817758336935 : Rat) / 549755813888), ((102219792117 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_8df49a4ec53f0922 : q11EdgeS003G035082F03AtanSeries.lo = N3.frac (2575922367185302394478189846365074038400687014252163351095040326850025066336959588760556375976684547134467844029043485978469230832501712714919153959719833737665) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8392899c28da6c82 : q11EdgeS003G035082F03AtanSeries.hi = N3.frac (2575922367213471830991677483390865482315675253702657181179740900592307333212034957159241177467417894082158712653613344473502537508293339794895390600489026151999) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F03AtanSeries_exact : atser q11EdgeS003G035082F03AtanRatio = q11EdgeS003G035082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G035082F03AtanRatio q11EdgeS003G035082F03AtanDown q11EdgeS003G035082F03AtanUp q11EdgeS003G035082F03AtanH0 q11EdgeS003G035082F03AtanP6 q11EdgeS003G035082F03AtanSeries
    q11EdgeS003G035082F03AtanDown_exact q11EdgeS003G035082F03AtanUp_exact q11EdgeS003G035082F03AtanH0_exact q11EdgeS003G035082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F03AtanDown = N3.frac (91804604435) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G035082F03AtanUp = N3.frac (22951151109) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G035082F03AtanH0 = N3.frac (1785357947240945964468971180720858858450199638955290234294026222414303633890840020296081437386362566665148481560192693579593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f0099adf1e3cd62
  have hBridge7 : q11EdgeS003G035082F03AtanP6 = N3.frac (358404590909660295264786175203629710756664150819133180662658749148579164248465718820133673137813885801744508457316340962617431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7b5ec5bd777b338c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (91804604435 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91804604435 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G035082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (91804604435 : Int) * (1785357947240945964468971180720858858450199638955290234294026222414303633890840020296081437386362566665148481560192693579593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (163904080121338643903283464077493345653486235001070236609981548832262475795331628033149127939801235696185273450174381876451699553294955 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanH0) = N3.frac (163904080121338643903283464077493345653486235001070236609981548832262475795331628033149127939801235696185273450174381876451699553294955) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (91804604435 : Int) * (358404590909660295264786175203629710756664150819133180662658749148579164248465718820133673137813885801744508457316340962617431640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (32903191696149360227008998399425831172229016906095702880318777640977203216113289371940306776240589026679417431857438763734680434003231201171875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanP6) = N3.frac (32903191696149360227008998399425831172229016906095702880318777640977203216113289371940306776240589026679417431857438763734680434003231201171875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (32903191696149360227008998399425831172229016906095702880318777640977203216113289371940306776240589026679417431857438763734680434003231201171875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (32903191696149360227008998399425831172229016906095702880318777640977203216113289371940306776240589026679417431857438763734680434003231201171875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanP6) / (13 : Rat)) = N3.frac (32903191696149360227008998399425831172229016906095702880318777640977203216113289371940306776240589026679417431857438763734680434003231201171875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((163904080121338643903283464077493345653486235001070236609981548832262475795331628033149127939801235696185273450174381876451699553294955 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (32903191696149360227008998399425831172229016906095702880318777640977203216113289371940306776240589026679417431857438763734680434003231201171875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2575922367185302394478189846365074038400687014252163351095040326850025066336959588760556375976684547134467844029043485978469230832501712714919153959719833737665 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanH0) - ((q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanP6) / (13 : Rat))) = N3.frac (2575922367185302394478189846365074038400687014252163351095040326850025066336959588760556375976684547134467844029043485978469230832501712714919153959719833737665) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((163904080121338643903283464077493345653486235001070236609981548832262475795331628033149127939801235696185273450174381876451699553294955 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (32903191696149360227008998399425831172229016906095702880318777640977203216113289371940306776240589026679417431857438763734680434003231201171875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2575922367185347998301880709378348672872468618454168060512472175494217188162769983164213908995754056399659713485434463651029785242628248982000682438164657956415 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanH0) + ((q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanP6) / (13 : Rat))) = N3.frac (2575922367185347998301880709378348672872468618454168060512472175494217188162769983164213908995754056399659713485434463651029785242628248982000682438164657956415) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22951151109 : Int) * 1099511627776 - (91804604435 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G035082F03AtanUp - q11EdgeS003G035082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2575922367185347998301880709378348672872468618454168060512472175494217188162769983164213908995754056399659713485434463651029785242628248982000682438164657956415 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2575922367213471830991677483390865482315675253702657181179740900592307333212034957159241177467417894082158712653613344473502537508293339794895390600489026151999 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanH0) + ((q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G035082F03AtanUp - q11EdgeS003G035082F03AtanDown)) = N3.frac (2575922367213471830991677483390865482315675253702657181179740900592307333212034957159241177467417894082158712653613344473502537508293339794895390600489026151999) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G035082F03AtanSeries.lo = N3.frac (2575922367185302394478189846365074038400687014252163351095040326850025066336959588760556375976684547134467844029043485978469230832501712714919153959719833737665) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8df49a4ec53f0922
  have hBridge52 : q11EdgeS003G035082F03AtanSeries.hi = N3.frac (2575922367213471830991677483390865482315675253702657181179740900592307333212034957159241177467417894082158712653613344473502537508293339794895390600489026151999) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8392899c28da6c82
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2575922367185302394478189846365074038400687014252163351095040326850025066336959588760556375976684547134467844029043485978469230832501712714919153959719833737665 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2575922367185302394478189846365074038400687014252163351095040326850025066336959588760556375976684547134467844029043485978469230832501712714919153959719833737665 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanH0) - ((q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanP6) / (13 : Rat))) = q11EdgeS003G035082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2575922367213471830991677483390865482315675253702657181179740900592307333212034957159241177467417894082158712653613344473502537508293339794895390600489026151999 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2575922367213471830991677483390865482315675253702657181179740900592307333212034957159241177467417894082158712653613344473502537508293339794895390600489026151999 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanH0) + ((q11EdgeS003G035082F03AtanDown * q11EdgeS003G035082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G035082F03AtanUp - q11EdgeS003G035082F03AtanDown)) = q11EdgeS003G035082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f1fa2c7ab0b02689 : q11EdgeS003G035082F03AtanShifted.lo = N3.frac (2575922367185302394478189846365074038400687014252163351095040326850025066336959588760556375976684547134467844029043485978469230832501712714919153959719833737665) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c5f7b3dce5ac9a0 : q11EdgeS003G035082F03AtanShifted.hi = N3.frac (2575922367213471830991677483390865482315675253702657181179740900592307333212034957159241177467417894082158712653613344473502537508293339794895390600489026151999) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F03AtanShifted_exact : atanS q11EdgeS003G035082F03AtanReduced = q11EdgeS003G035082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G035082F03AtanReduced q11EdgeS003G035082F03AtanRatio q11EdgeS003G035082F03AtanIndex q11EdgeS003G035082F03AtanSeries q11EdgeS003G035082F03AtanShifted
    q11EdgeS003G035082F03AtanIndex_exact q11EdgeS003G035082F03AtanRatio_exact q11EdgeS003G035082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F03AtanSeries.lo = N3.frac (2575922367185302394478189846365074038400687014252163351095040326850025066336959588760556375976684547134467844029043485978469230832501712714919153959719833737665) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8df49a4ec53f0922
  have hBridge5 : q11EdgeS003G035082F03AtanSeries.hi = N3.frac (2575922367213471830991677483390865482315675253702657181179740900592307333212034957159241177467417894082158712653613344473502537508293339794895390600489026151999) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8392899c28da6c82
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2575922367185302394478189846365074038400687014252163351095040326850025066336959588760556375976684547134467844029043485978469230832501712714919153959719833737665 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2575922367185302394478189846365074038400687014252163351095040326850025066336959588760556375976684547134467844029043485978469230832501712714919153959719833737665 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G035082F03AtanSeries.lo) = N3.frac (2575922367185302394478189846365074038400687014252163351095040326850025066336959588760556375976684547134467844029043485978469230832501712714919153959719833737665) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2575922367213471830991677483390865482315675253702657181179740900592307333212034957159241177467417894082158712653613344473502537508293339794895390600489026151999 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2575922367213471830991677483390865482315675253702657181179740900592307333212034957159241177467417894082158712653613344473502537508293339794895390600489026151999 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G035082F03AtanSeries.hi) = N3.frac (2575922367213471830991677483390865482315675253702657181179740900592307333212034957159241177467417894082158712653613344473502537508293339794895390600489026151999) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G035082F03AtanShifted.lo = N3.frac (2575922367185302394478189846365074038400687014252163351095040326850025066336959588760556375976684547134467844029043485978469230832501712714919153959719833737665) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1fa2c7ab0b02689
  have hBridge17 : q11EdgeS003G035082F03AtanShifted.hi = N3.frac (2575922367213471830991677483390865482315675253702657181179740900592307333212034957159241177467417894082158712653613344473502537508293339794895390600489026151999) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c5f7b3dce5ac9a0
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2575922367185302394478189846365074038400687014252163351095040326850025066336959588760556375976684547134467844029043485978469230832501712714919153959719833737665 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2575922367185302394478189846365074038400687014252163351095040326850025066336959588760556375976684547134467844029043485978469230832501712714919153959719833737665 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G035082F03AtanSeries.lo) = q11EdgeS003G035082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2575922367213471830991677483390865482315675253702657181179740900592307333212034957159241177467417894082158712653613344473502537508293339794895390600489026151999 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2575922367213471830991677483390865482315675253702657181179740900592307333212034957159241177467417894082158712653613344473502537508293339794895390600489026151999 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G035082F03AtanSeries.hi) = q11EdgeS003G035082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G035082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a584c41f2ce99b1c : q11EdgeS003G035082F03AtanPositive.lo = N3.frac (4386615495425311682385920869872504293673591483202010198931478269706137187664100693036289406105355860220225197443145396058568809714461778979521093274307943457450741423235843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52a008516f756738 : q11EdgeS003G035082F03AtanPositive.hi = N3.frac (4386615495427998129211720815925635692944666550741015908467139149822576993930710092036284751968584377312130907485275624931774897098600482774488488734006888552951944822148905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F03AtanPositive_exact : atanP q11EdgeS003G035082F03AtanMagnitude = q11EdgeS003G035082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G035082F03AtanMagnitude q11EdgeS003G035082F03AtanReduced q11EdgeS003G035082F03AtanShifted q11EdgeS003G035082F03AtanPositive
    q11EdgeS003G035082F03AtanReduced_exact q11EdgeS003G035082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F03AtanMagnitude = N3.frac (10117511673281637563383) (844769744650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (844769744650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844769744649999999999 rfl
  have hInt7 : (1 : Int) * 844769744650000000000 < (10117511673281637563383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9272741928631637563382 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G035082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G035082F03AtanShifted.lo = N3.frac (2575922367185302394478189846365074038400687014252163351095040326850025066336959588760556375976684547134467844029043485978469230832501712714919153959719833737665) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1fa2c7ab0b02689
  have hBridge24 : q11EdgeS003G035082F03AtanShifted.hi = N3.frac (2575922367213471830991677483390865482315675253702657181179740900592307333212034957159241177467417894082158712653613344473502537508293339794895390600489026151999) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c5f7b3dce5ac9a0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2575922367213471830991677483390865482315675253702657181179740900592307333212034957159241177467417894082158712653613344473502537508293339794895390600489026151999 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4386615495425311682385920869872504293673591483202010198931478269706137187664100693036289406105355860220225197443145396058568809714461778979521093274307943457450741423235843057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082F03AtanShifted.hi) = N3.frac (4386615495425311682385920869872504293673591483202010198931478269706137187664100693036289406105355860220225197443145396058568809714461778979521093274307943457450741423235843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2575922367185302394478189846365074038400687014252163351095040326850025066336959588760556375976684547134467844029043485978469230832501712714919153959719833737665 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4386615495427998129211720815925635692944666550741015908467139149822576993930710092036284751968584377312130907485275624931774897098600482774488488734006888552951944822148905999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082F03AtanShifted.lo) = N3.frac (4386615495427998129211720815925635692944666550741015908467139149822576993930710092036284751968584377312130907485275624931774897098600482774488488734006888552951944822148905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G035082F03AtanPositive.lo = N3.frac (4386615495425311682385920869872504293673591483202010198931478269706137187664100693036289406105355860220225197443145396058568809714461778979521093274307943457450741423235843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a584c41f2ce99b1c
  have hBridge46 : q11EdgeS003G035082F03AtanPositive.hi = N3.frac (4386615495427998129211720815925635692944666550741015908467139149822576993930710092036284751968584377312130907485275624931774897098600482774488488734006888552951944822148905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52a008516f756738
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4386615495425311682385920869872504293673591483202010198931478269706137187664100693036289406105355860220225197443145396058568809714461778979521093274307943457450741423235843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4386615495425311682385920869872504293673591483202010198931478269706137187664100693036289406105355860220225197443145396058568809714461778979521093274307943457450741423235843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082F03AtanShifted.hi) = q11EdgeS003G035082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4386615495427998129211720815925635692944666550741015908467139149822576993930710092036284751968584377312130907485275624931774897098600482774488488734006888552951944822148905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4386615495427998129211720815925635692944666550741015908467139149822576993930710092036284751968584377312130907485275624931774897098600482774488488734006888552951944822148905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082F03AtanShifted.lo) = q11EdgeS003G035082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G035082F03AtanValue_exact : atanI q11EdgeS003G035082F03AtanArgument = q11EdgeS003G035082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G035082F03AtanArgument q11EdgeS003G035082F03AtanMagnitude q11EdgeS003G035082F03AtanPositive q11EdgeS003G035082F03AtanValue
    q11EdgeS003G035082F03AtanMagnitude_exact q11EdgeS003G035082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F03AtanArgument = N3.frac (10117511673281637563383) (844769744650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (844769744650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844769744649999999999 rfl
  have hInt7 : (0 : Int) * 844769744650000000000 ≤ (10117511673281637563383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10117511673281637563383 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G035082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082F03AtanPositive.lo = N3.frac (4386615495425311682385920869872504293673591483202010198931478269706137187664100693036289406105355860220225197443145396058568809714461778979521093274307943457450741423235843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a584c41f2ce99b1c
  have hBridge10 : q11EdgeS003G035082F03AtanPositive.hi = N3.frac (4386615495427998129211720815925635692944666550741015908467139149822576993930710092036284751968584377312130907485275624931774897098600482774488488734006888552951944822148905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52a008516f756738
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1635516673870 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4386615495425311682385920869872504293673591483202010198931478269706137187664100693036289406105355860220225197443145396058568809714461778979521093274307943457450741423235843057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1900114868955795156514937106079002582097876866192277341903521870687914665972214186425873671809522298170432178620732798346685934019530427858939700662101489600112748749737951232 rfl
  have hInt13 : (4386615495425311682385920869872504293673591483202010198931478269706137187664100693036289406105355860220225197443145396058568809714461778979521093274307943457450741423235843057 : Int) * 1099511627776 < ((1635516673870 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1048882729697839054179945491792981494134095953087919726941975322829892271208757120068464354366884757006801635109786069625517892402657722742803969843167348799887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G035082F03AtanPositive.lo) = N3.frac (1635516673870) 1099511627776 := root129_rdn_cert (1635516673870 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1635516673872 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4386615495427998129211720815925635692944666550741015908467139149822576993930710092036284751968584377312130907485275624931774897098600482774488488734006888552951944822148905999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1904896792671127944031545902763345889167210111024419689809548483291893459657192226434030336017000285324875851844473382020926120964651815997894959021412574905878453218101428223 rfl
  have hInt17 : (4386615495427998129211720815925635692944666550741015908467139149822576993930710092036284751968584377312130907485275624931774897098600482774488488734006888552951944822148905999 : Int) * 1099511627776 ≤ (1635516673872 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1044100805982506266663336695108638187064762708255777379035948710225913477523779080060307690159406769852357961886045485951277705457536334603848711483856263494121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G035082F03AtanPositive.hi) = N3.frac (1635516673872) 1099511627776 := root129_rup_cert (1635516673872 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G035082F03AtanValue.lo = N3.frac (817758336935) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G035082F03AtanValue.hi = N3.frac (102219792117) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1635516673870 : Int) * 549755813888 = (817758336935 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G035082F03AtanPositive.lo) = q11EdgeS003G035082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1635516673872 : Int) * 68719476736 = (102219792117 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G035082F03AtanPositive.hi) = q11EdgeS003G035082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G035082F03 : EV := ⟨⟨((5620247548879 : Rat) / 1099511627776), ((5620247548887 : Rat) / 1099511627776)⟩, ⟨((1934137628183 : Rat) / 1099511627776), ((241767203523 : Rat) / 137438953472)⟩, ⟨((817758336935 : Rat) / 549755813888), ((102219792117 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS003G035082F03AtU_exact : edge q11EdgeS003G035082F03U q11EdgeS003G035082Y = q11EdgeS003G035082F03 := by
  refine q11Edge082_exact q11EdgeS003G035082F03U q11EdgeS003G035082Y q11EdgeS003G035082F03LogArgument q11EdgeS003G035082F03AtanArgument q11EdgeS003G035082F03LogValue q11EdgeS003G035082F03AtanValue q11EdgeS003G035082F03
    q11EdgeS003G035082F03LogArgument_exact q11EdgeS003G035082F03AtanArgument_exact q11EdgeS003G035082F03LogValue_exact q11EdgeS003G035082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F03U = N3.frac (30352535019844912690149) (5244950450726883005000) := rfl
  have hBridge5 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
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
  have hInt17 : 0 < (5244950450726883005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5244950450726883004999 rfl
  have hInt18 : (0 : Int) * 5244950450726883005000 ≤ (30352535019844912690149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30352535019844912690149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G035082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1048990090145376601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048990090145376600 rfl
  have hInt22 : (0 : Int) * 1048990090145376601 ≤ (506861846790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506861846790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G035082F03LogValue.lo = N3.frac (1934137628183) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G035082F03LogValue.hi = N3.frac (241767203523) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1934137628183 : Int) * (1099511627776 : Int) = (1934137628183 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F03LogValue.lo) = N3.frac (1934137628183) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (241767203523 : Int) * (137438953472 : Int) = (241767203523 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F03LogValue.hi) = N3.frac (241767203523) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G035082F03AtanValue.lo = N3.frac (817758336935) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G035082F03AtanValue.hi = N3.frac (102219792117) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1934137628183 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (834626000407 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F03LogValue.lo) - (1 : Rat)) = N3.frac (834626000407) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (30352535019844912690149 : Int) * (834626000407 : Int) * (5766884007683180015230260346880000 : Int) = (25333014905826561852005178738890643 : Int) * 5244950450726883005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F03LogValue.lo) - (1 : Rat))) = N3.frac (25333014905826561852005178738890643) (5766884007683180015230260346880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4505378131002484386898640896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (506861846790000000 : Int) * (817758336935 : Int) * (4505378131002484386898640896 : Int) = (3238207038178071626473828125 : Int) * 1048990090145376601 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G035082Y * q11EdgeS003G035082F03AtanValue.lo) = N3.frac (3238207038178071626473828125) (4505378131002484386898640896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4505378131002484386898640896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((25333014905826561852005178738890643 : Int) * 4505378131002484386898640896 + (3238207038178071626473828125 : Int) * 5766884007683180015230260346880000) * (5766884007683180015230260346880000 : Int) = (29477919914694493533891678738890643 : Int) * 5766884007683180015230260346880000 * 4505378131002484386898640896 := rfl
  have hBridge57 : ((q11EdgeS003G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F03AtanValue.lo)) = N3.frac (29477919914694493533891678738890643) (5766884007683180015230260346880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((241767203523 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (104328250051 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F03LogValue.hi) - (1 : Rat)) = N3.frac (104328250051) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (720860500960397501903782543360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (30352535019844912690149 : Int) * (104328250051 : Int) * (720860500960397501903782543360000 : Int) = (3166626863232114298378127956447599 : Int) * 5244950450726883005000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS003G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F03LogValue.hi) - (1 : Rat))) = N3.frac (3166626863232114298378127956447599) (720860500960397501903782543360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (563172266375310548362330112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (506861846790000000 : Int) * (102219792117 : Int) * (563172266375310548362330112 : Int) = (404775879772753935581484375 : Int) * 1048990090145376601 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS003G035082Y * q11EdgeS003G035082F03AtanValue.hi) = N3.frac (404775879772753935581484375) (563172266375310548362330112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (720860500960397501903782543360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (563172266375310548362330112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (720860500960397501903782543360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3166626863232114298378127956447599 : Int) * 563172266375310548362330112 + (404775879772753935581484375 : Int) * 720860500960397501903782543360000) * (720860500960397501903782543360000 : Int) = (3684739989341239335922427956447599 : Int) * 720860500960397501903782543360000 * 563172266375310548362330112 := rfl
  have hBridge77 : ((q11EdgeS003G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F03AtanValue.hi)) = N3.frac (3684739989341239335922427956447599) (720860500960397501903782543360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5766884007683180015230260346880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5620247548879 : Int) * 5766884007683180015230260346880000 ≤ (29477919914694493533891678738890643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5412962999157710917553466237779968 rfl
  have hInt80 : (29477919914694493533891678738890643 : Int) * 1099511627776 < ((5620247548879 : Int)+1) * 5766884007683180015230260346880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353921008525469097676794109100031 rfl
  have hBridge81 : (rdn ((q11EdgeS003G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F03AtanValue.lo))) = N3.frac (5620247548879) 1099511627776 := root129_rdn_cert (5620247548879 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (720860500960397501903782543360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5620247548887 : Int)-1) * 720860500960397501903782543360000 < (3684739989341239335922427956447599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498843134298674928793796239949823 rfl
  have hInt84 : (3684739989341239335922427956447599 : Int) * 1099511627776 ≤ (5620247548887 : Int) * 720860500960397501903782543360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222017366661722573109986303410176 rfl
  have hBridge85 : (rup ((q11EdgeS003G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F03AtanValue.hi))) = N3.frac (5620247548887) 1099511627776 := root129_rup_cert (5620247548887 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G035082F03.g.lo = N3.frac (5620247548879) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5620247548879 : Int) * 1099511627776 = (5620247548879 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F03AtanValue.lo))) = q11EdgeS003G035082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G035082F03.g.hi = N3.frac (5620247548887) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5620247548887 : Int) * 1099511627776 = (5620247548887 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F03AtanValue.hi))) = q11EdgeS003G035082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G035082F03.l.lo = N3.frac (1934137628183) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1934137628183 : Int) * 1099511627776 = (1934137628183 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F03LogValue.lo) = q11EdgeS003G035082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G035082F03.l.hi = N3.frac (241767203523) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (241767203523 : Int) * 137438953472 = (241767203523 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F03LogValue.hi) = q11EdgeS003G035082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G035082F03.a.lo = N3.frac (817758336935) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (817758336935 : Int) * 549755813888 = (817758336935 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G035082F03AtanValue.lo = q11EdgeS003G035082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G035082F03.a.hi = N3.frac (102219792117) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (102219792117 : Int) * 68719476736 = (102219792117 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS003G035082F03AtanValue.hi = q11EdgeS003G035082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G035082F03_exact : edge (q11EdgeS003G035082X + frequencyEdge 3) q11EdgeS003G035082Y = q11EdgeS003G035082F03 := by
  rw [q11EdgeS003G035082F03U_exact]
  exact q11EdgeS003G035082F03AtU_exact

end Li2Lean.P0.Q11Data
end
