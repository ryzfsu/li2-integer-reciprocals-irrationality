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
def q11EdgeS003G035082F04U : Rat := ((35597485470571795695149 : Rat) / 5244950450726883005000)
def q11EdgeS003G035082F04LogArgument : Rat := ((1273603695120854334632679604287050928142132201 : Rat) / 27509505230580133188872563402957830025000000)
def q11EdgeS003G035082F04AtanArgument : Rat := ((35597485470571795695149 : Rat) / 2534309233950000000000)
theorem q11EdgeS003G035082F04U_exact : q11EdgeS003G035082X + frequencyEdge 4 = q11EdgeS003G035082F04U := by
  have hBridge1 : q11EdgeS003G035082X = N3.frac (11995208442300822172649) (5244950450726883005000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11995208442300822172649 : Int) * 2 + (9 : Int) * 5244950450726883005000) * (5244950450726883005000 : Int) = (35597485470571795695149 : Int) * 5244950450726883005000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G035082X + frequencyEdge 4) = N3.frac (35597485470571795695149) (5244950450726883005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G035082F04U = N3.frac (35597485470571795695149) (5244950450726883005000) := rfl
  have hInt9 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (35597485470571795695149 : Int) * 5244950450726883005000 = (35597485470571795695149 : Int) * 5244950450726883005000 := rfl
  have hBridge12 : (q11EdgeS003G035082X + frequencyEdge 4) = q11EdgeS003G035082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G035082F04LogArgument_exact : q11EdgeS003G035082F04U ^ 2 + q11EdgeS003G035082Y ^ 2 = q11EdgeS003G035082F04LogArgument := by
  have hBridge1 : q11EdgeS003G035082F04U = N3.frac (35597485470571795695149) (5244950450726883005000) := rfl
  have hInt2 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35597485470571795695149 : Int) * (35597485470571795695149 : Int) * (27509505230580133188872563402957830025000000 : Int) = (1267180971827570098800077104287050928142132201 : Int) * 5244950450726883005000 * 5244950450726883005000 := rfl
  have hBridge6 : (q11EdgeS003G035082F04U * q11EdgeS003G035082F04U) = N3.frac (1267180971827570098800077104287050928142132201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F04U ^ 2) = (q11EdgeS003G035082F04U * q11EdgeS003G035082F04U) := pow_two q11EdgeS003G035082F04U
  have hBridge8 : (q11EdgeS003G035082F04U ^ 2) = N3.frac (1267180971827570098800077104287050928142132201) (27509505230580133188872563402957830025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1267180971827570098800077104287050928142132201 : Int) * 1100380209223205327554902536118313201 + (256908931731369433304100000000000000 : Int) * 27509505230580133188872563402957830025000000) * (27509505230580133188872563402957830025000000 : Int) = (1273603695120854334632679604287050928142132201 : Int) * 27509505230580133188872563402957830025000000 * 1100380209223205327554902536118313201 := rfl
  have hBridge21 : ((q11EdgeS003G035082F04U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = N3.frac (1273603695120854334632679604287050928142132201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G035082F04LogArgument = N3.frac (1273603695120854334632679604287050928142132201) (27509505230580133188872563402957830025000000) := rfl
  have hInt23 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1273603695120854334632679604287050928142132201 : Int) * 27509505230580133188872563402957830025000000 = (1273603695120854334632679604287050928142132201 : Int) * 27509505230580133188872563402957830025000000 := rfl
  have hBridge26 : ((q11EdgeS003G035082F04U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = q11EdgeS003G035082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G035082F04AtanArgument_exact : q11EdgeS003G035082F04U / q11EdgeS003G035082Y = q11EdgeS003G035082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G035082F04U = N3.frac (35597485470571795695149) (5244950450726883005000) := rfl
  have hBridge2 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (506861846790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35597485470571795695149 : Int) * 1048990090145376601 * (2534309233950000000000 : Int) = (35597485470571795695149 : Int) * 5244950450726883005000 * (506861846790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G035082F04U / q11EdgeS003G035082Y) = N3.frac (35597485470571795695149) (2534309233950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G035082F04AtanArgument = N3.frac (35597485470571795695149) (2534309233950000000000) := rfl
  have hInt10 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35597485470571795695149 : Int) * 2534309233950000000000 = (35597485470571795695149 : Int) * 2534309233950000000000 := rfl
  have hBridge13 : (q11EdgeS003G035082F04U / q11EdgeS003G035082Y) = q11EdgeS003G035082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G035082F04LogK : Int := 6
def q11EdgeS003G035082F04LogDown : Rat := ((795373987683 : Rat) / 1099511627776)
def q11EdgeS003G035082F04LogUp : Rat := ((198843496921 : Rat) / 274877906944)
def q11EdgeS003G035082F04LogY : Rat := ((-304137640093 : Rat) / 1894885615459)
theorem q11EdgeS003G035082F04LogK_exact : logRed q11EdgeS003G035082F04LogArgument = q11EdgeS003G035082F04LogK := by
  have hBridge1 : q11EdgeS003G035082F04LogArgument = N3.frac (1273603695120854334632679604287050928142132201) (27509505230580133188872563402957830025000000) := rfl
  have hInt2 : (27509505230580133188872563402957830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6364223352644744265707618627890527813292199 : Int) * 1273603695120854334632679604287050928142132201 + (294643553584981935116792622612823753402593972 : Int) * 27509505230580133188872563402957830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G035082F04LogArgument.num = (1273603695120854334632679604287050928142132201 : Int) ∧ q11EdgeS003G035082F04LogArgument.den = (27509505230580133188872563402957830025000000 : Nat) := N3.canonical hInt2 (-6364223352644744265707618627890527813292199) (294643553584981935116792622612823753402593972) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1273603695120854334632679604287050928142132201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1273603695120854334632679604287050928142132201 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1273603695120854334632679604287050928142132201 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1273603695120854334632679604287050928142132201 : Int) * 1 * (880304167378564262043922028894650560800000000 : Int) = (1273603695120854334632679604287050928142132201 : Int) * 27509505230580133188872563402957830025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G035082F04LogArgument / pow2z (5 : Int)) = N3.frac (1273603695120854334632679604287050928142132201) (880304167378564262043922028894650560800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (880304167378564262043922028894650560800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 880304167378564262043922028894650560799999999 rfl
  have hInt41 : (4 : Int) * 880304167378564262043922028894650560800000000 < (1273603695120854334632679604287050928142132201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299594415848305955722350697282550541226396602 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G035082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G035082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G035082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1273603695120854334632679604287050928142132201 : Int) - (Nat.log2 27509505230580133188872563402957830025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G035082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G035082F04LogDown_exact : rdn (q11EdgeS003G035082F04LogArgument / pow2z q11EdgeS003G035082F04LogK) = q11EdgeS003G035082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G035082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G035082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F04LogArgument = N3.frac (1273603695120854334632679604287050928142132201) (27509505230580133188872563402957830025000000) := rfl
  have hInt10 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1760608334757128524087844057789301121600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1273603695120854334632679604287050928142132201 : Int) * 1 * (1760608334757128524087844057789301121600000000 : Int) = (1273603695120854334632679604287050928142132201 : Int) * 27509505230580133188872563402957830025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F04LogArgument / pow2z q11EdgeS003G035082F04LogK) = N3.frac (1273603695120854334632679604287050928142132201) (1760608334757128524087844057789301121600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1760608334757128524087844057789301121600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795373987683 : Int) * 1760608334757128524087844057789301121600000000 ≤ (1273603695120854334632679604287050928142132201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155495001470114324198583459510898556095614976 rfl
  have hInt18 : (1273603695120854334632679604287050928142132201 : Int) * 1099511627776 < ((795373987683 : Int)+1) * 1760608334757128524087844057789301121600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1605113333287014199889260598278402565504385023 rfl
  have hBridge19 : (rdn (q11EdgeS003G035082F04LogArgument / pow2z q11EdgeS003G035082F04LogK)) = N3.frac (795373987683) 1099511627776 := root129_rdn_cert (795373987683 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082F04LogDown = N3.frac (795373987683) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795373987683 : Int) * 1099511627776 = (795373987683 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G035082F04LogArgument / pow2z q11EdgeS003G035082F04LogK)) = q11EdgeS003G035082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082F04LogUp_exact : rup (q11EdgeS003G035082F04LogArgument / pow2z q11EdgeS003G035082F04LogK) = q11EdgeS003G035082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G035082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G035082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F04LogArgument = N3.frac (1273603695120854334632679604287050928142132201) (27509505230580133188872563402957830025000000) := rfl
  have hInt10 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1760608334757128524087844057789301121600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1273603695120854334632679604287050928142132201 : Int) * 1 * (1760608334757128524087844057789301121600000000 : Int) = (1273603695120854334632679604287050928142132201 : Int) * 27509505230580133188872563402957830025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F04LogArgument / pow2z q11EdgeS003G035082F04LogK) = N3.frac (1273603695120854334632679604287050928142132201) (1760608334757128524087844057789301121600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1760608334757128524087844057789301121600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795373987684 : Int)-1) * 1760608334757128524087844057789301121600000000 < (1273603695120854334632679604287050928142132201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155495001470114324198583459510898556095614975 rfl
  have hInt18 : (1273603695120854334632679604287050928142132201 : Int) * 1099511627776 ≤ (795373987684 : Int) * 1760608334757128524087844057789301121600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1605113333287014199889260598278402565504385024 rfl
  have hBridge19 : (rup (q11EdgeS003G035082F04LogArgument / pow2z q11EdgeS003G035082F04LogK)) = N3.frac (795373987684) 1099511627776 := root129_rup_cert (795373987684 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082F04LogUp = N3.frac (198843496921) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795373987684 : Int) * 274877906944 = (198843496921 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G035082F04LogArgument / pow2z q11EdgeS003G035082F04LogK)) = q11EdgeS003G035082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082F04LogY_exact : logCoordinate q11EdgeS003G035082F04LogDown = q11EdgeS003G035082F04LogY := by
  have hBridge1 : q11EdgeS003G035082F04LogDown = N3.frac (795373987683) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((795373987683 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-304137640093 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G035082F04LogDown - (1 : Rat)) = N3.frac (-304137640093) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((795373987683 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1894885615459 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G035082F04LogDown + (1 : Rat)) = N3.frac (1894885615459) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-304137640093 : Int) * 1099511627776 * (1894885615459 : Int) = (-304137640093 : Int) * 1099511627776 * (1894885615459 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G035082F04LogDown - (1 : Rat)) / (q11EdgeS003G035082F04LogDown + (1 : Rat))) = N3.frac (-304137640093) (1894885615459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G035082F04LogDown = ((q11EdgeS003G035082F04LogDown - (1 : Rat)) / (q11EdgeS003G035082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G035082F04LogDown = N3.frac (-304137640093) (1894885615459) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G035082F04LogY = N3.frac (-304137640093) (1894885615459) := rfl
  have hInt23 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-304137640093 : Int) * 1894885615459 = (-304137640093 : Int) * 1894885615459 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G035082F04LogDown = q11EdgeS003G035082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G035082F04LogH0 : Rat := ((297993559178838238132774887309873104065672629880055260604571585027138476389379680931456710809221717613531816991320819388506964 : Rat) / 295416799362112436282904723924342199368517650307234361426285739462941080419886744113395927856477641921439279599902940516463495)
def q11EdgeS003G035082F04LogH1 : Rat := ((27856951989226490409600095302704826727491881730586969225806094503990741587475439174533963575634062181 : Rat) / 82275246214469616883121972626152579798088473497288181072477938439028958804617367839240786476781634895)
def q11EdgeS003G035082F04LogH2 : Rat := ((4668878909818998756101746807227287545520541214150569496224040728682547764384 : Rat) / 22914120504548927232754186064040238300699017542306174950151830804363312814295)
def q11EdgeS003G035082F04LogH3 : Rat := ((1302455328017695542766820009646903300270044353187615 : Rat) / 8934396671140050870312724868919012944510562390866373)
def q11EdgeS003G035082F04LogH4 : Rat := ((40329003789499818227025332 : Rat) / 355468558071669888758287419)
def q11EdgeS003G035082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082F04LogP1 : Rat := ((92499704121339201048649 : Rat) / 3590591495673433219780681)
def q11EdgeS003G035082F04LogP2 : Rat := ((8556195262535296375916245910916462581264725201 : Rat) / 12892347288802382208243470229320364999293740823761)
def q11EdgeS003G035082F04LogP3 : Rat := ((791445530188919101496793915429935712636133221411074817489852017303449 : Rat) / 46291152534442277237887244573818663233735388974355908990205718796693561241)
def q11EdgeS003G035082F04LogP4 : Rat := ((73208477370631449275047250553689689286518880729475834239276490598238758862998486994044490401 : Rat) / 166212618615090135117418126517479959188057522216743800146420077654603957181045187554021790862185121)
def q11EdgeS003G035082F04LogP5 : Rat := ((6771762495957165505173405398340244362068255850038729495514892458506390163335601598178587380915604921482780014518249 : Rat) / 596801614872954416733140856412812523976803333954008810962193413056446627110882311340193793649449781659473292121016041447401)
def q11EdgeS003G035082F04LogP6 : Rat := ((626386027256019256858198134306797216923855470186822287148730714893117657960449839520725039706255234476872639538605261143924498505347295601 : Rat) / 2142870802967001667318904894074360295544735895973333002341229390540681164231746045739335841285037021696656343931203075132887959963382598867017460081)
theorem q11EdgeS003G035082F04LogH6_exact : hsum (q11EdgeS003G035082F04LogY ^ 2) 6 0 = q11EdgeS003G035082F04LogH6 := by
  have hBridge1 : q11EdgeS003G035082F04LogY = N3.frac (-304137640093) (1894885615459) := rfl
  have hInt2 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304137640093 : Int) * (-304137640093 : Int) * (3590591495673433219780681 : Int) = (92499704121339201048649 : Int) * 1894885615459 * 1894885615459 := rfl
  have hBridge6 : (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) = N3.frac (92499704121339201048649) (3590591495673433219780681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F04LogY ^ 2) = (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) := pow_two q11EdgeS003G035082F04LogY
  have hBridge8 : (q11EdgeS003G035082F04LogY ^ 2) = N3.frac (92499704121339201048649) (3590591495673433219780681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G035082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G035082F04LogH5_exact : hsum (q11EdgeS003G035082F04LogY ^ 2) 5 1 = q11EdgeS003G035082F04LogH5 := by
  have hBridge1 : q11EdgeS003G035082F04LogY = N3.frac (-304137640093) (1894885615459) := rfl
  have hInt2 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304137640093 : Int) * (-304137640093 : Int) * (3590591495673433219780681 : Int) = (92499704121339201048649 : Int) * 1894885615459 * 1894885615459 := rfl
  have hBridge6 : (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) = N3.frac (92499704121339201048649) (3590591495673433219780681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F04LogY ^ 2) = (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) := pow_two q11EdgeS003G035082F04LogY
  have hBridge8 : (q11EdgeS003G035082F04LogY ^ 2) = N3.frac (92499704121339201048649) (3590591495673433219780681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92499704121339201048649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3590591495673433219780681 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G035082F04LogY ^ 2) * q11EdgeS003G035082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082F04LogY ^ 2) * q11EdgeS003G035082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082F04LogY ^ 2) * q11EdgeS003G035082F04LogH6)) = q11EdgeS003G035082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F04LogY ^ 2) 5 0 q11EdgeS003G035082F04LogH6 q11EdgeS003G035082F04LogH5 q11EdgeS003G035082F04LogH6_exact hBridge32
theorem q11EdgeS003G035082F04LogH4_exact : hsum (q11EdgeS003G035082F04LogY ^ 2) 4 2 = q11EdgeS003G035082F04LogH4 := by
  have hBridge1 : q11EdgeS003G035082F04LogY = N3.frac (-304137640093) (1894885615459) := rfl
  have hInt2 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304137640093 : Int) * (-304137640093 : Int) * (3590591495673433219780681 : Int) = (92499704121339201048649 : Int) * 1894885615459 * 1894885615459 := rfl
  have hBridge6 : (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) = N3.frac (92499704121339201048649) (3590591495673433219780681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F04LogY ^ 2) = (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) := pow_two q11EdgeS003G035082F04LogY
  have hBridge8 : (q11EdgeS003G035082F04LogY ^ 2) = N3.frac (92499704121339201048649) (3590591495673433219780681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F04LogH4 = N3.frac (40329003789499818227025332) (355468558071669888758287419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39496506452407765417587491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92499704121339201048649 : Int) * (1 : Int) * (39496506452407765417587491 : Int) = (92499704121339201048649 : Int) * 3590591495673433219780681 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G035082F04LogY ^ 2) * q11EdgeS003G035082F04LogH5) = N3.frac (92499704121339201048649) (39496506452407765417587491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39496506452407765417587491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355468558071669888758287419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39496506452407765417587491 + (92499704121339201048649 : Int) * 9) * (355468558071669888758287419 : Int) = (40329003789499818227025332 : Int) * 9 * 39496506452407765417587491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082F04LogY ^ 2) * q11EdgeS003G035082F04LogH5)) = N3.frac (40329003789499818227025332) (355468558071669888758287419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355468558071669888758287419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355468558071669888758287419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40329003789499818227025332 : Int) * 355468558071669888758287419 = (40329003789499818227025332 : Int) * 355468558071669888758287419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082F04LogY ^ 2) * q11EdgeS003G035082F04LogH5)) = q11EdgeS003G035082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F04LogY ^ 2) 4 1 q11EdgeS003G035082F04LogH5 q11EdgeS003G035082F04LogH4 q11EdgeS003G035082F04LogH5_exact hBridge32
theorem q11EdgeS003G035082F04LogH3_exact : hsum (q11EdgeS003G035082F04LogY ^ 2) 3 3 = q11EdgeS003G035082F04LogH3 := by
  have hBridge1 : q11EdgeS003G035082F04LogY = N3.frac (-304137640093) (1894885615459) := rfl
  have hInt2 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304137640093 : Int) * (-304137640093 : Int) * (3590591495673433219780681 : Int) = (92499704121339201048649 : Int) * 1894885615459 * 1894885615459 := rfl
  have hBridge6 : (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) = N3.frac (92499704121339201048649) (3590591495673433219780681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F04LogY ^ 2) = (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) := pow_two q11EdgeS003G035082F04LogY
  have hBridge8 : (q11EdgeS003G035082F04LogY ^ 2) = N3.frac (92499704121339201048649) (3590591495673433219780681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F04LogH3 = N3.frac (1302455328017695542766820009646903300270044353187615) (8934396671140050870312724868919012944510562390866373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F04LogH4 = N3.frac (40329003789499818227025332) (355468558071669888758287419) := rfl
  have hInt19 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355468558071669888758287419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1276342381591435838616103552702716134930080341552339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92499704121339201048649 : Int) * (40329003789499818227025332 : Int) * (1276342381591435838616103552702716134930080341552339 : Int) = (3730420918037100592959493849169595048566287376468 : Int) * 3590591495673433219780681 * 355468558071669888758287419 := rfl
  have hBridge23 : ((q11EdgeS003G035082F04LogY ^ 2) * q11EdgeS003G035082F04LogH4) = N3.frac (3730420918037100592959493849169595048566287376468) (1276342381591435838616103552702716134930080341552339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1276342381591435838616103552702716134930080341552339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8934396671140050870312724868919012944510562390866373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1276342381591435838616103552702716134930080341552339 + (3730420918037100592959493849169595048566287376468 : Int) * 7) * (8934396671140050870312724868919012944510562390866373 : Int) = (1302455328017695542766820009646903300270044353187615 : Int) * 7 * 1276342381591435838616103552702716134930080341552339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082F04LogY ^ 2) * q11EdgeS003G035082F04LogH4)) = N3.frac (1302455328017695542766820009646903300270044353187615) (8934396671140050870312724868919012944510562390866373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8934396671140050870312724868919012944510562390866373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8934396671140050870312724868919012944510562390866373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1302455328017695542766820009646903300270044353187615 : Int) * 8934396671140050870312724868919012944510562390866373 = (1302455328017695542766820009646903300270044353187615 : Int) * 8934396671140050870312724868919012944510562390866373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082F04LogY ^ 2) * q11EdgeS003G035082F04LogH4)) = q11EdgeS003G035082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F04LogY ^ 2) 3 2 q11EdgeS003G035082F04LogH4 q11EdgeS003G035082F04LogH3 q11EdgeS003G035082F04LogH4_exact hBridge32
theorem q11EdgeS003G035082F04LogH2_exact : hsum (q11EdgeS003G035082F04LogY ^ 2) 2 4 = q11EdgeS003G035082F04LogH2 := by
  have hBridge1 : q11EdgeS003G035082F04LogY = N3.frac (-304137640093) (1894885615459) := rfl
  have hInt2 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304137640093 : Int) * (-304137640093 : Int) * (3590591495673433219780681 : Int) = (92499704121339201048649 : Int) * 1894885615459 * 1894885615459 := rfl
  have hBridge6 : (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) = N3.frac (92499704121339201048649) (3590591495673433219780681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F04LogY ^ 2) = (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) := pow_two q11EdgeS003G035082F04LogY
  have hBridge8 : (q11EdgeS003G035082F04LogY ^ 2) = N3.frac (92499704121339201048649) (3590591495673433219780681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F04LogH2 = N3.frac (4668878909818998756101746807227287545520541214150569496224040728682547764384) (22914120504548927232754186064040238300699017542306174950151830804363312814295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F04LogH3 = N3.frac (1302455328017695542766820009646903300270044353187615) (8934396671140050870312724868919012944510562390866373) := rfl
  have hInt19 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8934396671140050870312724868919012944510562390866373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4582824100909785446550837212808047660139803508461234990030366160872662562859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92499704121339201048649 : Int) * (1302455328017695542766820009646903300270044353187615 : Int) * (4582824100909785446550837212808047660139803508461234990030366160872662562859 : Int) = (17210961781842661910181918883847977076147541137866901238734913561977040305 : Int) * 3590591495673433219780681 * 8934396671140050870312724868919012944510562390866373 := rfl
  have hBridge23 : ((q11EdgeS003G035082F04LogY ^ 2) * q11EdgeS003G035082F04LogH3) = N3.frac (17210961781842661910181918883847977076147541137866901238734913561977040305) (4582824100909785446550837212808047660139803508461234990030366160872662562859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4582824100909785446550837212808047660139803508461234990030366160872662562859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22914120504548927232754186064040238300699017542306174950151830804363312814295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4582824100909785446550837212808047660139803508461234990030366160872662562859 + (17210961781842661910181918883847977076147541137866901238734913561977040305 : Int) * 5) * (22914120504548927232754186064040238300699017542306174950151830804363312814295 : Int) = (4668878909818998756101746807227287545520541214150569496224040728682547764384 : Int) * 5 * 4582824100909785446550837212808047660139803508461234990030366160872662562859 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082F04LogY ^ 2) * q11EdgeS003G035082F04LogH3)) = N3.frac (4668878909818998756101746807227287545520541214150569496224040728682547764384) (22914120504548927232754186064040238300699017542306174950151830804363312814295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22914120504548927232754186064040238300699017542306174950151830804363312814295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22914120504548927232754186064040238300699017542306174950151830804363312814295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4668878909818998756101746807227287545520541214150569496224040728682547764384 : Int) * 22914120504548927232754186064040238300699017542306174950151830804363312814295 = (4668878909818998756101746807227287545520541214150569496224040728682547764384 : Int) * 22914120504548927232754186064040238300699017542306174950151830804363312814295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082F04LogY ^ 2) * q11EdgeS003G035082F04LogH3)) = q11EdgeS003G035082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F04LogY ^ 2) 2 3 q11EdgeS003G035082F04LogH3 q11EdgeS003G035082F04LogH2 q11EdgeS003G035082F04LogH3_exact hBridge32
theorem q11EdgeS003G035082F04LogH1_exact : hsum (q11EdgeS003G035082F04LogY ^ 2) 1 5 = q11EdgeS003G035082F04LogH1 := by
  have hBridge1 : q11EdgeS003G035082F04LogY = N3.frac (-304137640093) (1894885615459) := rfl
  have hInt2 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304137640093 : Int) * (-304137640093 : Int) * (3590591495673433219780681 : Int) = (92499704121339201048649 : Int) * 1894885615459 * 1894885615459 := rfl
  have hBridge6 : (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) = N3.frac (92499704121339201048649) (3590591495673433219780681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F04LogY ^ 2) = (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) := pow_two q11EdgeS003G035082F04LogY
  have hBridge8 : (q11EdgeS003G035082F04LogY ^ 2) = N3.frac (92499704121339201048649) (3590591495673433219780681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F04LogH1 = N3.frac (27856951989226490409600095302704826727491881730586969225806094503990741587475439174533963575634062181) (82275246214469616883121972626152579798088473497288181072477938439028958804617367839240786476781634895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F04LogH2 = N3.frac (4668878909818998756101746807227287545520541214150569496224040728682547764384) (22914120504548927232754186064040238300699017542306174950151830804363312814295) := rfl
  have hInt19 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22914120504548927232754186064040238300699017542306174950151830804363312814295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82275246214469616883121972626152579798088473497288181072477938439028958804617367839240786476781634895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92499704121339201048649 : Int) * (4668878909818998756101746807227287545520541214150569496224040728682547764384 : Int) * (82275246214469616883121972626152579798088473497288181072477938439028958804617367839240786476781634895 : Int) = (431869917736618115226104427320633461462390564824242201646781690981088652602983228120368083373517216 : Int) * 3590591495673433219780681 * 22914120504548927232754186064040238300699017542306174950151830804363312814295 := rfl
  have hBridge23 : ((q11EdgeS003G035082F04LogY ^ 2) * q11EdgeS003G035082F04LogH2) = N3.frac (431869917736618115226104427320633461462390564824242201646781690981088652602983228120368083373517216) (82275246214469616883121972626152579798088473497288181072477938439028958804617367839240786476781634895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82275246214469616883121972626152579798088473497288181072477938439028958804617367839240786476781634895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82275246214469616883121972626152579798088473497288181072477938439028958804617367839240786476781634895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82275246214469616883121972626152579798088473497288181072477938439028958804617367839240786476781634895 + (431869917736618115226104427320633461462390564824242201646781690981088652602983228120368083373517216 : Int) * 3) * (82275246214469616883121972626152579798088473497288181072477938439028958804617367839240786476781634895 : Int) = (27856951989226490409600095302704826727491881730586969225806094503990741587475439174533963575634062181 : Int) * 3 * 82275246214469616883121972626152579798088473497288181072477938439028958804617367839240786476781634895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082F04LogY ^ 2) * q11EdgeS003G035082F04LogH2)) = N3.frac (27856951989226490409600095302704826727491881730586969225806094503990741587475439174533963575634062181) (82275246214469616883121972626152579798088473497288181072477938439028958804617367839240786476781634895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82275246214469616883121972626152579798088473497288181072477938439028958804617367839240786476781634895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82275246214469616883121972626152579798088473497288181072477938439028958804617367839240786476781634895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27856951989226490409600095302704826727491881730586969225806094503990741587475439174533963575634062181 : Int) * 82275246214469616883121972626152579798088473497288181072477938439028958804617367839240786476781634895 = (27856951989226490409600095302704826727491881730586969225806094503990741587475439174533963575634062181 : Int) * 82275246214469616883121972626152579798088473497288181072477938439028958804617367839240786476781634895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082F04LogY ^ 2) * q11EdgeS003G035082F04LogH2)) = q11EdgeS003G035082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F04LogY ^ 2) 1 4 q11EdgeS003G035082F04LogH2 q11EdgeS003G035082F04LogH1 q11EdgeS003G035082F04LogH2_exact hBridge32
theorem q11EdgeS003G035082F04LogH0_exact : hsum (q11EdgeS003G035082F04LogY ^ 2) 0 6 = q11EdgeS003G035082F04LogH0 := by
  have hBridge1 : q11EdgeS003G035082F04LogY = N3.frac (-304137640093) (1894885615459) := rfl
  have hInt2 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304137640093 : Int) * (-304137640093 : Int) * (3590591495673433219780681 : Int) = (92499704121339201048649 : Int) * 1894885615459 * 1894885615459 := rfl
  have hBridge6 : (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) = N3.frac (92499704121339201048649) (3590591495673433219780681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F04LogY ^ 2) = (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) := pow_two q11EdgeS003G035082F04LogY
  have hBridge8 : (q11EdgeS003G035082F04LogY ^ 2) = N3.frac (92499704121339201048649) (3590591495673433219780681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F04LogH0 = N3.frac (297993559178838238132774887309873104065672629880055260604571585027138476389379680931456710809221717613531816991320819388506964) (295416799362112436282904723924342199368517650307234361426285739462941080419886744113395927856477641921439279599902940516463495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F04LogH1 = N3.frac (27856951989226490409600095302704826727491881730586969225806094503990741587475439174533963575634062181) (82275246214469616883121972626152579798088473497288181072477938439028958804617367839240786476781634895) := rfl
  have hInt19 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82275246214469616883121972626152579798088473497288181072477938439028958804617367839240786476781634895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (295416799362112436282904723924342199368517650307234361426285739462941080419886744113395927856477641921439279599902940516463495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92499704121339201048649 : Int) * (27856951989226490409600095302704826727491881730586969225806094503990741587475439174533963575634062181 : Int) * (295416799362112436282904723924342199368517650307234361426285739462941080419886744113395927856477641921439279599902940516463495 : Int) = (2576759816725801849870163385530904697154979572820899178285845564197395969492936818060782952744075692092537391417878872043469 : Int) * 3590591495673433219780681 * 82275246214469616883121972626152579798088473497288181072477938439028958804617367839240786476781634895 := rfl
  have hBridge23 : ((q11EdgeS003G035082F04LogY ^ 2) * q11EdgeS003G035082F04LogH1) = N3.frac (2576759816725801849870163385530904697154979572820899178285845564197395969492936818060782952744075692092537391417878872043469) (295416799362112436282904723924342199368517650307234361426285739462941080419886744113395927856477641921439279599902940516463495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (295416799362112436282904723924342199368517650307234361426285739462941080419886744113395927856477641921439279599902940516463495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (295416799362112436282904723924342199368517650307234361426285739462941080419886744113395927856477641921439279599902940516463495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 295416799362112436282904723924342199368517650307234361426285739462941080419886744113395927856477641921439279599902940516463495 + (2576759816725801849870163385530904697154979572820899178285845564197395969492936818060782952744075692092537391417878872043469 : Int) * 1) * (295416799362112436282904723924342199368517650307234361426285739462941080419886744113395927856477641921439279599902940516463495 : Int) = (297993559178838238132774887309873104065672629880055260604571585027138476389379680931456710809221717613531816991320819388506964 : Int) * 1 * 295416799362112436282904723924342199368517650307234361426285739462941080419886744113395927856477641921439279599902940516463495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082F04LogY ^ 2) * q11EdgeS003G035082F04LogH1)) = N3.frac (297993559178838238132774887309873104065672629880055260604571585027138476389379680931456710809221717613531816991320819388506964) (295416799362112436282904723924342199368517650307234361426285739462941080419886744113395927856477641921439279599902940516463495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (295416799362112436282904723924342199368517650307234361426285739462941080419886744113395927856477641921439279599902940516463495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (295416799362112436282904723924342199368517650307234361426285739462941080419886744113395927856477641921439279599902940516463495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (297993559178838238132774887309873104065672629880055260604571585027138476389379680931456710809221717613531816991320819388506964 : Int) * 295416799362112436282904723924342199368517650307234361426285739462941080419886744113395927856477641921439279599902940516463495 = (297993559178838238132774887309873104065672629880055260604571585027138476389379680931456710809221717613531816991320819388506964 : Int) * 295416799362112436282904723924342199368517650307234361426285739462941080419886744113395927856477641921439279599902940516463495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082F04LogY ^ 2) * q11EdgeS003G035082F04LogH1)) = q11EdgeS003G035082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F04LogY ^ 2) 0 5 q11EdgeS003G035082F04LogH1 q11EdgeS003G035082F04LogH0 q11EdgeS003G035082F04LogH1_exact hBridge32
theorem q11EdgeS003G035082F04LogP0_exact : (q11EdgeS003G035082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G035082F04LogP0 := by
  have hBridge1 : q11EdgeS003G035082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G035082F04LogP1_exact : (q11EdgeS003G035082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G035082F04LogP1 := by
  have hBridge1 : q11EdgeS003G035082F04LogP1 = N3.frac (92499704121339201048649) (3590591495673433219780681) := rfl
  have hBridge2 : q11EdgeS003G035082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082F04LogY = N3.frac (-304137640093) (1894885615459) := rfl
  have hInt4 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304137640093 : Int) * (-304137640093 : Int) * (3590591495673433219780681 : Int) = (92499704121339201048649 : Int) * 1894885615459 * 1894885615459 := rfl
  have hBridge8 : (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) = N3.frac (92499704121339201048649) (3590591495673433219780681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F04LogY ^ 2) = (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) := pow_two q11EdgeS003G035082F04LogY
  have hBridge10 : (q11EdgeS003G035082F04LogY ^ 2) = N3.frac (92499704121339201048649) (3590591495673433219780681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92499704121339201048649 : Int) * (3590591495673433219780681 : Int) = (92499704121339201048649 : Int) * 1 * 3590591495673433219780681 := rfl
  have hBridge15 : (q11EdgeS003G035082F04LogP0 * (q11EdgeS003G035082F04LogY ^ 2)) = N3.frac (92499704121339201048649) (3590591495673433219780681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92499704121339201048649 : Int) * 3590591495673433219780681 = (92499704121339201048649 : Int) * 3590591495673433219780681 := rfl
  have hBridge19 : (q11EdgeS003G035082F04LogP0 * (q11EdgeS003G035082F04LogY ^ 2)) = q11EdgeS003G035082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F04LogY ^ 2) 0 q11EdgeS003G035082F04LogP0 q11EdgeS003G035082F04LogP1 q11EdgeS003G035082F04LogP0_exact hBridge19
theorem q11EdgeS003G035082F04LogP2_exact : (q11EdgeS003G035082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G035082F04LogP2 := by
  have hBridge1 : q11EdgeS003G035082F04LogP2 = N3.frac (8556195262535296375916245910916462581264725201) (12892347288802382208243470229320364999293740823761) := rfl
  have hBridge2 : q11EdgeS003G035082F04LogP1 = N3.frac (92499704121339201048649) (3590591495673433219780681) := rfl
  have hBridge3 : q11EdgeS003G035082F04LogY = N3.frac (-304137640093) (1894885615459) := rfl
  have hInt4 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304137640093 : Int) * (-304137640093 : Int) * (3590591495673433219780681 : Int) = (92499704121339201048649 : Int) * 1894885615459 * 1894885615459 := rfl
  have hBridge8 : (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) = N3.frac (92499704121339201048649) (3590591495673433219780681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F04LogY ^ 2) = (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) := pow_two q11EdgeS003G035082F04LogY
  have hBridge10 : (q11EdgeS003G035082F04LogY ^ 2) = N3.frac (92499704121339201048649) (3590591495673433219780681) := hBridge9.trans hBridge8
  have hInt11 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12892347288802382208243470229320364999293740823761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92499704121339201048649 : Int) * (92499704121339201048649 : Int) * (12892347288802382208243470229320364999293740823761 : Int) = (8556195262535296375916245910916462581264725201 : Int) * 3590591495673433219780681 * 3590591495673433219780681 := rfl
  have hBridge15 : (q11EdgeS003G035082F04LogP1 * (q11EdgeS003G035082F04LogY ^ 2)) = N3.frac (8556195262535296375916245910916462581264725201) (12892347288802382208243470229320364999293740823761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12892347288802382208243470229320364999293740823761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12892347288802382208243470229320364999293740823761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8556195262535296375916245910916462581264725201 : Int) * 12892347288802382208243470229320364999293740823761 = (8556195262535296375916245910916462581264725201 : Int) * 12892347288802382208243470229320364999293740823761 := rfl
  have hBridge19 : (q11EdgeS003G035082F04LogP1 * (q11EdgeS003G035082F04LogY ^ 2)) = q11EdgeS003G035082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F04LogY ^ 2) 1 q11EdgeS003G035082F04LogP1 q11EdgeS003G035082F04LogP2 q11EdgeS003G035082F04LogP1_exact hBridge19
theorem q11EdgeS003G035082F04LogP3_exact : (q11EdgeS003G035082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G035082F04LogP3 := by
  have hBridge1 : q11EdgeS003G035082F04LogP3 = N3.frac (791445530188919101496793915429935712636133221411074817489852017303449) (46291152534442277237887244573818663233735388974355908990205718796693561241) := rfl
  have hBridge2 : q11EdgeS003G035082F04LogP2 = N3.frac (8556195262535296375916245910916462581264725201) (12892347288802382208243470229320364999293740823761) := rfl
  have hBridge3 : q11EdgeS003G035082F04LogY = N3.frac (-304137640093) (1894885615459) := rfl
  have hInt4 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304137640093 : Int) * (-304137640093 : Int) * (3590591495673433219780681 : Int) = (92499704121339201048649 : Int) * 1894885615459 * 1894885615459 := rfl
  have hBridge8 : (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) = N3.frac (92499704121339201048649) (3590591495673433219780681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F04LogY ^ 2) = (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) := pow_two q11EdgeS003G035082F04LogY
  have hBridge10 : (q11EdgeS003G035082F04LogY ^ 2) = N3.frac (92499704121339201048649) (3590591495673433219780681) := hBridge9.trans hBridge8
  have hInt11 : (12892347288802382208243470229320364999293740823761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46291152534442277237887244573818663233735388974355908990205718796693561241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8556195262535296375916245910916462581264725201 : Int) * (92499704121339201048649 : Int) * (46291152534442277237887244573818663233735388974355908990205718796693561241 : Int) = (791445530188919101496793915429935712636133221411074817489852017303449 : Int) * 12892347288802382208243470229320364999293740823761 * 3590591495673433219780681 := rfl
  have hBridge15 : (q11EdgeS003G035082F04LogP2 * (q11EdgeS003G035082F04LogY ^ 2)) = N3.frac (791445530188919101496793915429935712636133221411074817489852017303449) (46291152534442277237887244573818663233735388974355908990205718796693561241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46291152534442277237887244573818663233735388974355908990205718796693561241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46291152534442277237887244573818663233735388974355908990205718796693561241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (791445530188919101496793915429935712636133221411074817489852017303449 : Int) * 46291152534442277237887244573818663233735388974355908990205718796693561241 = (791445530188919101496793915429935712636133221411074817489852017303449 : Int) * 46291152534442277237887244573818663233735388974355908990205718796693561241 := rfl
  have hBridge19 : (q11EdgeS003G035082F04LogP2 * (q11EdgeS003G035082F04LogY ^ 2)) = q11EdgeS003G035082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F04LogY ^ 2) 2 q11EdgeS003G035082F04LogP2 q11EdgeS003G035082F04LogP3 q11EdgeS003G035082F04LogP2_exact hBridge19
theorem q11EdgeS003G035082F04LogP4_exact : (q11EdgeS003G035082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G035082F04LogP4 := by
  have hBridge1 : q11EdgeS003G035082F04LogP4 = N3.frac (73208477370631449275047250553689689286518880729475834239276490598238758862998486994044490401) (166212618615090135117418126517479959188057522216743800146420077654603957181045187554021790862185121) := rfl
  have hBridge2 : q11EdgeS003G035082F04LogP3 = N3.frac (791445530188919101496793915429935712636133221411074817489852017303449) (46291152534442277237887244573818663233735388974355908990205718796693561241) := rfl
  have hBridge3 : q11EdgeS003G035082F04LogY = N3.frac (-304137640093) (1894885615459) := rfl
  have hInt4 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304137640093 : Int) * (-304137640093 : Int) * (3590591495673433219780681 : Int) = (92499704121339201048649 : Int) * 1894885615459 * 1894885615459 := rfl
  have hBridge8 : (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) = N3.frac (92499704121339201048649) (3590591495673433219780681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F04LogY ^ 2) = (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) := pow_two q11EdgeS003G035082F04LogY
  have hBridge10 : (q11EdgeS003G035082F04LogY ^ 2) = N3.frac (92499704121339201048649) (3590591495673433219780681) := hBridge9.trans hBridge8
  have hInt11 : (46291152534442277237887244573818663233735388974355908990205718796693561241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166212618615090135117418126517479959188057522216743800146420077654603957181045187554021790862185121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (791445530188919101496793915429935712636133221411074817489852017303449 : Int) * (92499704121339201048649 : Int) * (166212618615090135117418126517479959188057522216743800146420077654603957181045187554021790862185121 : Int) = (73208477370631449275047250553689689286518880729475834239276490598238758862998486994044490401 : Int) * 46291152534442277237887244573818663233735388974355908990205718796693561241 * 3590591495673433219780681 := rfl
  have hBridge15 : (q11EdgeS003G035082F04LogP3 * (q11EdgeS003G035082F04LogY ^ 2)) = N3.frac (73208477370631449275047250553689689286518880729475834239276490598238758862998486994044490401) (166212618615090135117418126517479959188057522216743800146420077654603957181045187554021790862185121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166212618615090135117418126517479959188057522216743800146420077654603957181045187554021790862185121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166212618615090135117418126517479959188057522216743800146420077654603957181045187554021790862185121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73208477370631449275047250553689689286518880729475834239276490598238758862998486994044490401 : Int) * 166212618615090135117418126517479959188057522216743800146420077654603957181045187554021790862185121 = (73208477370631449275047250553689689286518880729475834239276490598238758862998486994044490401 : Int) * 166212618615090135117418126517479959188057522216743800146420077654603957181045187554021790862185121 := rfl
  have hBridge19 : (q11EdgeS003G035082F04LogP3 * (q11EdgeS003G035082F04LogY ^ 2)) = q11EdgeS003G035082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F04LogY ^ 2) 3 q11EdgeS003G035082F04LogP3 q11EdgeS003G035082F04LogP4 q11EdgeS003G035082F04LogP3_exact hBridge19
theorem q11EdgeS003G035082F04LogP5_exact : (q11EdgeS003G035082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G035082F04LogP5 := by
  have hBridge1 : q11EdgeS003G035082F04LogP5 = N3.frac (6771762495957165505173405398340244362068255850038729495514892458506390163335601598178587380915604921482780014518249) (596801614872954416733140856412812523976803333954008810962193413056446627110882311340193793649449781659473292121016041447401) := rfl
  have hBridge2 : q11EdgeS003G035082F04LogP4 = N3.frac (73208477370631449275047250553689689286518880729475834239276490598238758862998486994044490401) (166212618615090135117418126517479959188057522216743800146420077654603957181045187554021790862185121) := rfl
  have hBridge3 : q11EdgeS003G035082F04LogY = N3.frac (-304137640093) (1894885615459) := rfl
  have hInt4 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304137640093 : Int) * (-304137640093 : Int) * (3590591495673433219780681 : Int) = (92499704121339201048649 : Int) * 1894885615459 * 1894885615459 := rfl
  have hBridge8 : (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) = N3.frac (92499704121339201048649) (3590591495673433219780681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F04LogY ^ 2) = (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) := pow_two q11EdgeS003G035082F04LogY
  have hBridge10 : (q11EdgeS003G035082F04LogY ^ 2) = N3.frac (92499704121339201048649) (3590591495673433219780681) := hBridge9.trans hBridge8
  have hInt11 : (166212618615090135117418126517479959188057522216743800146420077654603957181045187554021790862185121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (596801614872954416733140856412812523976803333954008810962193413056446627110882311340193793649449781659473292121016041447401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73208477370631449275047250553689689286518880729475834239276490598238758862998486994044490401 : Int) * (92499704121339201048649 : Int) * (596801614872954416733140856412812523976803333954008810962193413056446627110882311340193793649449781659473292121016041447401 : Int) = (6771762495957165505173405398340244362068255850038729495514892458506390163335601598178587380915604921482780014518249 : Int) * 166212618615090135117418126517479959188057522216743800146420077654603957181045187554021790862185121 * 3590591495673433219780681 := rfl
  have hBridge15 : (q11EdgeS003G035082F04LogP4 * (q11EdgeS003G035082F04LogY ^ 2)) = N3.frac (6771762495957165505173405398340244362068255850038729495514892458506390163335601598178587380915604921482780014518249) (596801614872954416733140856412812523976803333954008810962193413056446627110882311340193793649449781659473292121016041447401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (596801614872954416733140856412812523976803333954008810962193413056446627110882311340193793649449781659473292121016041447401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (596801614872954416733140856412812523976803333954008810962193413056446627110882311340193793649449781659473292121016041447401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6771762495957165505173405398340244362068255850038729495514892458506390163335601598178587380915604921482780014518249 : Int) * 596801614872954416733140856412812523976803333954008810962193413056446627110882311340193793649449781659473292121016041447401 = (6771762495957165505173405398340244362068255850038729495514892458506390163335601598178587380915604921482780014518249 : Int) * 596801614872954416733140856412812523976803333954008810962193413056446627110882311340193793649449781659473292121016041447401 := rfl
  have hBridge19 : (q11EdgeS003G035082F04LogP4 * (q11EdgeS003G035082F04LogY ^ 2)) = q11EdgeS003G035082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F04LogY ^ 2) 4 q11EdgeS003G035082F04LogP4 q11EdgeS003G035082F04LogP5 q11EdgeS003G035082F04LogP4_exact hBridge19
theorem q11EdgeS003G035082F04LogP6_exact : (q11EdgeS003G035082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G035082F04LogP6 := by
  have hBridge1 : q11EdgeS003G035082F04LogP6 = N3.frac (626386027256019256858198134306797216923855470186822287148730714893117657960449839520725039706255234476872639538605261143924498505347295601) (2142870802967001667318904894074360295544735895973333002341229390540681164231746045739335841285037021696656343931203075132887959963382598867017460081) := rfl
  have hBridge2 : q11EdgeS003G035082F04LogP5 = N3.frac (6771762495957165505173405398340244362068255850038729495514892458506390163335601598178587380915604921482780014518249) (596801614872954416733140856412812523976803333954008810962193413056446627110882311340193793649449781659473292121016041447401) := rfl
  have hBridge3 : q11EdgeS003G035082F04LogY = N3.frac (-304137640093) (1894885615459) := rfl
  have hInt4 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304137640093 : Int) * (-304137640093 : Int) * (3590591495673433219780681 : Int) = (92499704121339201048649 : Int) * 1894885615459 * 1894885615459 := rfl
  have hBridge8 : (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) = N3.frac (92499704121339201048649) (3590591495673433219780681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F04LogY ^ 2) = (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) := pow_two q11EdgeS003G035082F04LogY
  have hBridge10 : (q11EdgeS003G035082F04LogY ^ 2) = N3.frac (92499704121339201048649) (3590591495673433219780681) := hBridge9.trans hBridge8
  have hInt11 : (596801614872954416733140856412812523976803333954008810962193413056446627110882311340193793649449781659473292121016041447401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2142870802967001667318904894074360295544735895973333002341229390540681164231746045739335841285037021696656343931203075132887959963382598867017460081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6771762495957165505173405398340244362068255850038729495514892458506390163335601598178587380915604921482780014518249 : Int) * (92499704121339201048649 : Int) * (2142870802967001667318904894074360295544735895973333002341229390540681164231746045739335841285037021696656343931203075132887959963382598867017460081 : Int) = (626386027256019256858198134306797216923855470186822287148730714893117657960449839520725039706255234476872639538605261143924498505347295601 : Int) * 596801614872954416733140856412812523976803333954008810962193413056446627110882311340193793649449781659473292121016041447401 * 3590591495673433219780681 := rfl
  have hBridge15 : (q11EdgeS003G035082F04LogP5 * (q11EdgeS003G035082F04LogY ^ 2)) = N3.frac (626386027256019256858198134306797216923855470186822287148730714893117657960449839520725039706255234476872639538605261143924498505347295601) (2142870802967001667318904894074360295544735895973333002341229390540681164231746045739335841285037021696656343931203075132887959963382598867017460081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2142870802967001667318904894074360295544735895973333002341229390540681164231746045739335841285037021696656343931203075132887959963382598867017460081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2142870802967001667318904894074360295544735895973333002341229390540681164231746045739335841285037021696656343931203075132887959963382598867017460081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (626386027256019256858198134306797216923855470186822287148730714893117657960449839520725039706255234476872639538605261143924498505347295601 : Int) * 2142870802967001667318904894074360295544735895973333002341229390540681164231746045739335841285037021696656343931203075132887959963382598867017460081 = (626386027256019256858198134306797216923855470186822287148730714893117657960449839520725039706255234476872639538605261143924498505347295601 : Int) * 2142870802967001667318904894074360295544735895973333002341229390540681164231746045739335841285037021696656343931203075132887959963382598867017460081 := rfl
  have hBridge19 : (q11EdgeS003G035082F04LogP5 * (q11EdgeS003G035082F04LogY ^ 2)) = q11EdgeS003G035082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F04LogY ^ 2) 5 q11EdgeS003G035082F04LogP5 q11EdgeS003G035082F04LogP6 q11EdgeS003G035082F04LogP5_exact hBridge19
def q11EdgeS003G035082F04LogPositive : QI := ⟨((2108354297799 : Rat) / 549755813888), ((1054177148953 : Rat) / 274877906944)⟩
theorem q11EdgeS003G035082F04LogPositive_exact : logPos q11EdgeS003G035082F04LogArgument q11EdgeS003G035082F04LogK = q11EdgeS003G035082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G035082F04LogArgument q11EdgeS003G035082F04LogK q11EdgeS003G035082F04LogDown q11EdgeS003G035082F04LogUp q11EdgeS003G035082F04LogY q11EdgeS003G035082F04LogH0 q11EdgeS003G035082F04LogP6 q11EdgeS003G035082F04LogPositive
    q11EdgeS003G035082F04LogDown_exact q11EdgeS003G035082F04LogUp_exact q11EdgeS003G035082F04LogY_exact q11EdgeS003G035082F04LogH0_exact q11EdgeS003G035082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F04LogDown = N3.frac (795373987683) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G035082F04LogUp = N3.frac (198843496921) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G035082F04LogY = N3.frac (-304137640093) (1894885615459) := rfl
  have hBridge7 : q11EdgeS003G035082F04LogH0 = N3.frac (297993559178838238132774887309873104065672629880055260604571585027138476389379680931456710809221717613531816991320819388506964) (295416799362112436282904723924342199368517650307234361426285739462941080419886744113395927856477641921439279599902940516463495) := rfl
  have hBridge8 : q11EdgeS003G035082F04LogP6 = N3.frac (626386027256019256858198134306797216923855470186822287148730714893117657960449839520725039706255234476872639538605261143924498505347295601) (2142870802967001667318904894074360295544735895973333002341229390540681164231746045739335841285037021696656343931203075132887959963382598867017460081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (795373987683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795373987682 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G035082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1894885615459 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1894885615458 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-304137640093 : Int) * 1 < (0 : Int) * 1894885615459 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304137640092 rfl
  have hBridge16 : q11EdgeS003G035082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G035082F04LogY) = N3.frac (304137640093) (1894885615459) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-304137640093) (1894885615459))
  have hInt18 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (295416799362112436282904723924342199368517650307234361426285739462941080419886744113395927856477641921439279599902940516463495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (559781043676204342432289840033635650202139248950928323391400302482630033293691507262387888042865999132179488651759666717202797045181169205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-304137640093 : Int) * (297993559178838238132774887309873104065672629880055260604571585027138476389379680931456710809221717613531816991320819388506964 : Int) * (559781043676204342432289840033635650202139248950928323391400302482630033293691507262387888042865999132179488651759666717202797045181169205 : Int) = (-90631057851565600691092117024038819089826277342421044608704514317438389569785535526658556114304657536983618622710673471879587357656107652 : Int) * 1894885615459 * 295416799362112436282904723924342199368517650307234361426285739462941080419886744113395927856477641921439279599902940516463495 := rfl
  have hBridge22 : (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogH0) = N3.frac (-90631057851565600691092117024038819089826277342421044608704514317438389569785535526658556114304657536983618622710673471879587357656107652) (559781043676204342432289840033635650202139248950928323391400302482630033293691507262387888042865999132179488651759666717202797045181169205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (559781043676204342432289840033635650202139248950928323391400302482630033293691507262387888042865999132179488651759666717202797045181169205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (559781043676204342432289840033635650202139248950928323391400302482630033293691507262387888042865999132179488651759666717202797045181169205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-90631057851565600691092117024038819089826277342421044608704514317438389569785535526658556114304657536983618622710673471879587357656107652 : Int) * (559781043676204342432289840033635650202139248950928323391400302482630033293691507262387888042865999132179488651759666717202797045181169205 : Int) = (-181262115703131201382184234048077638179652554684842089217409028634876779139571071053317112228609315073967237245421346943759174715312215304 : Int) * 1 * 559781043676204342432289840033635650202139248950928323391400302482630033293691507262387888042865999132179488651759666717202797045181169205 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogH0)) = N3.frac (-181262115703131201382184234048077638179652554684842089217409028634876779139571071053317112228609315073967237245421346943759174715312215304) (559781043676204342432289840033635650202139248950928323391400302482630033293691507262387888042865999132179488651759666717202797045181169205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2142870802967001667318904894074360295544735895973333002341229390540681164231746045739335841285037021696656343931203075132887959963382598867017460081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4060495060329248477645462266633981410735000013909038905992916741625378100662360762786970960299294918305268992672494518577495820227305186957619295941284648992179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304137640093 : Int) * (626386027256019256858198134306797216923855470186822287148730714893117657960449839520725039706255234476872639538605261143924498505347295601 : Int) * (4060495060329248477645462266633981410735000013909038905992916741625378100662360762786970960299294918305268992672494518577495820227305186957619295941284648992179 : Int) = (190507568116875273110215986108284768004321603577629048240191761327937613219478369720533879740594188944124415976191248492987186599984832225467820130893 : Int) * 1894885615459 * 2142870802967001667318904894074360295544735895973333002341229390540681164231746045739335841285037021696656343931203075132887959963382598867017460081 := rfl
  have hBridge32 : ((-q11EdgeS003G035082F04LogY) * q11EdgeS003G035082F04LogP6) = N3.frac (190507568116875273110215986108284768004321603577629048240191761327937613219478369720533879740594188944124415976191248492987186599984832225467820130893) (4060495060329248477645462266633981410735000013909038905992916741625378100662360762786970960299294918305268992672494518577495820227305186957619295941284648992179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1894885615459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-304137640093 : Int) * (-304137640093 : Int) * (3590591495673433219780681 : Int) = (92499704121339201048649 : Int) * 1894885615459 * 1894885615459 := rfl
  have hBridge37 : (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) = N3.frac (92499704121339201048649) (3590591495673433219780681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G035082F04LogY ^ 2) = (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogY) := pow_two q11EdgeS003G035082F04LogY
  have hBridge39 : (q11EdgeS003G035082F04LogY ^ 2) = N3.frac (92499704121339201048649) (3590591495673433219780681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3590591495673433219780681 - (92499704121339201048649 : Int) * 1) * (3590591495673433219780681 : Int) = (3498091791552094018732032 : Int) * 1 * 3590591495673433219780681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G035082F04LogY ^ 2)) = N3.frac (3498091791552094018732032) (3590591495673433219780681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4060495060329248477645462266633981410735000013909038905992916741625378100662360762786970960299294918305268992672494518577495820227305186957619295941284648992179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3590591495673433219780681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3955889846364029572351823931558048565214529201700589237015037130684065821469945636679855557675943633344869837065783672549507142284754744225520188537180560293888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3498091791552094018732032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (190507568116875273110215986108284768004321603577629048240191761327937613219478369720533879740594188944124415976191248492987186599984832225467820130893 : Int) * 3590591495673433219780681 * (3955889846364029572351823931558048565214529201700589237015037130684065821469945636679855557675943633344869837065783672549507142284754744225520188537180560293888 : Int) = (190507568116875273110215986108284768004321603577629048240191761327937613219478369720533879740594188944124415976191248492987186599984832225467820130893 : Int) * 4060495060329248477645462266633981410735000013909038905992916741625378100662360762786970960299294918305268992672494518577495820227305186957619295941284648992179 * (3498091791552094018732032 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G035082F04LogY) * q11EdgeS003G035082F04LogP6) / ((1 : Rat) - (q11EdgeS003G035082F04LogY ^ 2))) = N3.frac (190507568116875273110215986108284768004321603577629048240191761327937613219478369720533879740594188944124415976191248492987186599984832225467820130893) (3955889846364029572351823931558048565214529201700589237015037130684065821469945636679855557675943633344869837065783672549507142284754744225520188537180560293888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3955889846364029572351823931558048565214529201700589237015037130684065821469945636679855557675943633344869837065783672549507142284754744225520188537180560293888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1977944923182014786175911965779024282607264600850294618507518565342032910734972818339927778837971816672434918532891836274753571142377372112760094268590280146944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (190507568116875273110215986108284768004321603577629048240191761327937613219478369720533879740594188944124415976191248492987186599984832225467820130893 : Int) * (1977944923182014786175911965779024282607264600850294618507518565342032910734972818339927778837971816672434918532891836274753571142377372112760094268590280146944 : Int) = (190507568116875273110215986108284768004321603577629048240191761327937613219478369720533879740594188944124415976191248492987186599984832225467820130893 : Int) * 1 * 3955889846364029572351823931558048565214529201700589237015037130684065821469945636679855557675943633344869837065783672549507142284754744225520188537180560293888 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G035082F04LogY) * q11EdgeS003G035082F04LogP6) / ((1 : Rat) - (q11EdgeS003G035082F04LogY ^ 2)))) = N3.frac (190507568116875273110215986108284768004321603577629048240191761327937613219478369720533879740594188944124415976191248492987186599984832225467820130893) (1977944923182014786175911965779024282607264600850294618507518565342032910734972818339927778837971816672434918532891836274753571142377372112760094268590280146944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G035082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G035082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G035082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G035082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((198843496921 : Int) * 1099511627776 - (795373987683 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G035082F04LogUp - q11EdgeS003G035082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795373987683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (795373987683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (795373987683 : Int) = (1 : Int) * 1099511627776 * (795373987683 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G035082F04LogUp - q11EdgeS003G035082F04LogDown) / q11EdgeS003G035082F04LogDown) = N3.frac (1) (795373987683) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (559781043676204342432289840033635650202139248950928323391400302482630033293691507262387888042865999132179488651759666717202797045181169205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1977944923182014786175911965779024282607264600850294618507518565342032910734972818339927778837971816672434918532891836274753571142377372112760094268590280146944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (29669173847730221792638679486685364239108969012754419277612778480130493661024592275098916682569577250086523777993377544121303567135660581691401414028854202204160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-181262115703131201382184234048077638179652554684842089217409028634876779139571071053317112228609315073967237245421346943759174715312215304 : Int) * 1977944923182014786175911965779024282607264600850294618507518565342032910734972818339927778837971816672434918532891836274753571142377372112760094268590280146944 - (190507568116875273110215986108284768004321603577629048240191761327937613219478369720533879740594188944124415976191248492987186599984832225467820130893 : Int) * 559781043676204342432289840033635650202139248950928323391400302482630033293691507262387888042865999132179488651759666717202797045181169205) * (29669173847730221792638679486685364239108969012754419277612778480130493661024592275098916682569577250086523777993377544121303567135660581691401414028854202204160 : Int) = (-9607144231046843498319777460408616646911687617526364338733447072080975629421460393631521112599095884141170925396801685454038665348758171663736312486045833257603 : Int) * 559781043676204342432289840033635650202139248950928323391400302482630033293691507262387888042865999132179488651759666717202797045181169205 * 1977944923182014786175911965779024282607264600850294618507518565342032910734972818339927778837971816672434918532891836274753571142377372112760094268590280146944 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082F04LogY) * q11EdgeS003G035082F04LogP6) / ((1 : Rat) - (q11EdgeS003G035082F04LogY ^ 2))))) = N3.frac (-9607144231046843498319777460408616646911687617526364338733447072080975629421460393631521112599095884141170925396801685454038665348758171663736312486045833257603) (29669173847730221792638679486685364239108969012754419277612778480130493661024592275098916682569577250086523777993377544121303567135660581691401414028854202204160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G035082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (29669173847730221792638679486685364239108969012754419277612778480130493661024592275098916682569577250086523777993377544121303567135660581691401414028854202204160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2829472908757230929626338909786735938940903569484178474198606346142815939047297694692508381134946560867931726264322046672945362771574075860157147791753216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-9607144231046843498319777460408616646911687617526364338733447072080975629421460393631521112599095884141170925396801685454038665348758171663736312486045833257603 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 29669173847730221792638679486685364239108969012754419277612778480130493661024592275098916682569577250086523777993377544121303567135660581691401414028854202204160) * (2829472908757230929626338909786735938940903569484178474198606346142815939047297694692508381134946560867931726264322046672945362771574075860157147791753216000000000000000000000 : Int) = (10851238344338947363053977596210178447635807032529983973266219145941168961761423248341780034373134153424658963632681638353975470874290662559754427984802471160564925625604088557 : Int) * 29669173847730221792638679486685364239108969012754419277612778480130493661024592275098916682569577250086523777993377544121303567135660581691401414028854202204160 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082F04LogY) * q11EdgeS003G035082F04LogP6) / ((1 : Rat) - (q11EdgeS003G035082F04LogY ^ 2))))) + ((q11EdgeS003G035082F04LogK : Rat) * L2.lo)) = N3.frac (10851238344338947363053977596210178447635807032529983973266219145941168961761423248341780034373134153424658963632681638353975470874290662559754427984802471160564925625604088557) (2829472908757230929626338909786735938940903569484178474198606346142815939047297694692508381134946560867931726264322046672945362771574075860157147791753216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (559781043676204342432289840033635650202139248950928323391400302482630033293691507262387888042865999132179488651759666717202797045181169205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1977944923182014786175911965779024282607264600850294618507518565342032910734972818339927778837971816672434918532891836274753571142377372112760094268590280146944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (29669173847730221792638679486685364239108969012754419277612778480130493661024592275098916682569577250086523777993377544121303567135660581691401414028854202204160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-181262115703131201382184234048077638179652554684842089217409028634876779139571071053317112228609315073967237245421346943759174715312215304 : Int) * 1977944923182014786175911965779024282607264600850294618507518565342032910734972818339927778837971816672434918532891836274753571142377372112760094268590280146944 + (190507568116875273110215986108284768004321603577629048240191761327937613219478369720533879740594188944124415976191248492987186599984832225467820130893 : Int) * 559781043676204342432289840033635650202139248950928323391400302482630033293691507262387888042865999132179488651759666717202797045181169205) * (29669173847730221792638679486685364239108969012754419277612778480130493661024592275098916682569577250086523777993377544121303567135660581691401414028854202204160 : Int) = (-9607144225331616454813519267102137063663144577396716231404575624875222789583331997047170020983079491923345257073069206168301210559142573664191345722011229330813 : Int) * 559781043676204342432289840033635650202139248950928323391400302482630033293691507262387888042865999132179488651759666717202797045181169205 * 1977944923182014786175911965779024282607264600850294618507518565342032910734972818339927778837971816672434918532891836274753571142377372112760094268590280146944 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082F04LogY) * q11EdgeS003G035082F04LogP6) / ((1 : Rat) - (q11EdgeS003G035082F04LogY ^ 2))))) = N3.frac (-9607144225331616454813519267102137063663144577396716231404575624875222789583331997047170020983079491923345257073069206168301210559142573664191345722011229330813) (29669173847730221792638679486685364239108969012754419277612778480130493661024592275098916682569577250086523777993377544121303567135660581691401414028854202204160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (29669173847730221792638679486685364239108969012754419277612778480130493661024592275098916682569577250086523777993377544121303567135660581691401414028854202204160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795373987683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (29669173847730221792638679486685364239108969012754419277612778480130493661024592275098916682569577250086523777993377544121303567135660581691401414028854202204160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-9607144225331616454813519267102137063663144577396716231404575624875222789583331997047170020983079491923345257073069206168301210559142573664191345722011229330813 : Int) * 795373987683 + (1 : Int) * 29669173847730221792638679486685364239108969012754419277612778480130493661024592275098916682569577250086523777993377544121303567135660581691401414028854202204160) * (29669173847730221792638679486685364239108969012754419277612778480130493661024592275098916682569577250086523777993377544121303567135660581691401414028854202204160 : Int) = (-9607144225294314287144999776943050596446271281375803609037820879348048178471653492691271122569621611176513836371853007807689356573750155625364236002652900007293 : Int) * 29669173847730221792638679486685364239108969012754419277612778480130493661024592275098916682569577250086523777993377544121303567135660581691401414028854202204160 * 795373987683 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082F04LogY) * q11EdgeS003G035082F04LogP6) / ((1 : Rat) - (q11EdgeS003G035082F04LogY ^ 2))))) + ((q11EdgeS003G035082F04LogUp - q11EdgeS003G035082F04LogDown) / q11EdgeS003G035082F04LogDown)) = N3.frac (-9607144225294314287144999776943050596446271281375803609037820879348048178471653492691271122569621611176513836371853007807689356573750155625364236002652900007293) (29669173847730221792638679486685364239108969012754419277612778480130493661024592275098916682569577250086523777993377544121303567135660581691401414028854202204160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G035082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (29669173847730221792638679486685364239108969012754419277612778480130493661024592275098916682569577250086523777993377544121303567135660581691401414028854202204160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2829472908757230929626338909786735938940903569484178474198606346142815939047297694692508381134946560867931726264322046672945362771574075860157147791753216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-9607144225294314287144999776943050596446271281375803609037820879348048178471653492691271122569621611176513836371853007807689356573750155625364236002652900007293 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 29669173847730221792638679486685364239108969012754419277612778480130493661024592275098916682569577250086523777993377544121303567135660581691401414028854202204160) * (2829472908757230929626338909786735938940903569484178474198606346142815939047297694692508381134946560867931726264322046672945362771574075860157147791753216000000000000000000000 : Int) = (10851238344887551299378363499239805997877396427392223135246874816756584722432608128772100101969152165148678070413722415669770267955567392267767952792370725320536011029444451603 : Int) * 29669173847730221792638679486685364239108969012754419277612778480130493661024592275098916682569577250086523777993377544121303567135660581691401414028854202204160 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082F04LogY) * q11EdgeS003G035082F04LogP6) / ((1 : Rat) - (q11EdgeS003G035082F04LogY ^ 2))))) + ((q11EdgeS003G035082F04LogUp - q11EdgeS003G035082F04LogDown) / q11EdgeS003G035082F04LogDown)) + ((q11EdgeS003G035082F04LogK : Rat) * L2.hi)) = N3.frac (10851238344887551299378363499239805997877396427392223135246874816756584722432608128772100101969152165148678070413722415669770267955567392267767952792370725320536011029444451603) (2829472908757230929626338909786735938940903569484178474198606346142815939047297694692508381134946560867931726264322046672945362771574075860157147791753216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2829472908757230929626338909786735938940903569484178474198606346142815939047297694692508381134946560867931726264322046672945362771574075860157147791753216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4216708595598 : Int) * 2829472908757230929626338909786735938940903569484178474198606346142815939047297694692508381134946560867931726264322046672945362771574075860157147791753216000000000000000000000 ≤ (10851238344338947363053977596210178447635807032529983973266219145941168961761423248341780034373134153424658963632681638353975470874290662559754427984802471160564925625604088557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1171981033814234163279234799507599163695438754344836174187526001410143662890064115556934798570088670461785978701674187056649964325169471848902050020094066340326552627924959232 rfl
  have hInt115 : (10851238344338947363053977596210178447635807032529983973266219145941168961761423248341780034373134153424658963632681638353975470874290662559754427984802471160564925625604088557 : Int) * 1099511627776 < ((4216708595598 : Int)+1) * 2829472908757230929626338909786735938940903569484178474198606346142815939047297694692508381134946560867931726264322046672945362771574075860157147791753216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1657491874942996766347104110279136775245464815139342300011080344732672276157233579135573582564857890406145747562647859616295398446404604011255097771659149659673447372075040767 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082F04LogY) * q11EdgeS003G035082F04LogP6) / ((1 : Rat) - (q11EdgeS003G035082F04LogY ^ 2))))) + ((q11EdgeS003G035082F04LogK : Rat) * L2.lo))) = N3.frac (4216708595598) 1099511627776 := root129_rdn_cert (4216708595598 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2829472908757230929626338909786735938940903569484178474198606346142815939047297694692508381134946560867931726264322046672945362771574075860157147791753216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4216708595812 : Int)-1) * 2829472908757230929626338909786735938940903569484178474198606346142815939047297694692508381134946560867931726264322046672945362771574075860157147791753216000000000000000000000 < (10851238344887551299378363499239805997877396427392223135246874816756584722432608128772100101969152165148678070413722415669770267955567392267767952792370725320536011029444451603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1690658500870644756562524736078021767682370719779670011907374522770078826396800013228764863317771379340032966322951579745478547547819166228157866028950671810358446986182524927 rfl
  have hInt119 : (10851238344887551299378363499239805997877396427392223135246874816756584722432608128772100101969152165148678070413722415669770267955567392267767952792370725320536011029444451603 : Int) * 1099511627776 ≤ (4216708595812 : Int) * 2829472908757230929626338909786735938940903569484178474198606346142815939047297694692508381134946560867931726264322046672945362771574075860157147791753216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1138814407886586173063814173708714171258532849704508462291231823372737112650497681463743517817175181527898759941370466927466815223754909631999281762802544189641553013817475072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082F04LogY) * q11EdgeS003G035082F04LogP6) / ((1 : Rat) - (q11EdgeS003G035082F04LogY ^ 2))))) + ((q11EdgeS003G035082F04LogUp - q11EdgeS003G035082F04LogDown) / q11EdgeS003G035082F04LogDown)) + ((q11EdgeS003G035082F04LogK : Rat) * L2.hi))) = N3.frac (4216708595812) 1099511627776 := root129_rup_cert (4216708595812 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G035082F04LogPositive.lo = N3.frac (2108354297799) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G035082F04LogPositive.hi = N3.frac (1054177148953) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4216708595598 : Int) * 549755813888 = (2108354297799 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082F04LogY) * q11EdgeS003G035082F04LogP6) / ((1 : Rat) - (q11EdgeS003G035082F04LogY ^ 2))))) + ((q11EdgeS003G035082F04LogK : Rat) * L2.lo))) = q11EdgeS003G035082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4216708595812 : Int) * 274877906944 = (1054177148953 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G035082F04LogY * q11EdgeS003G035082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082F04LogY) * q11EdgeS003G035082F04LogP6) / ((1 : Rat) - (q11EdgeS003G035082F04LogY ^ 2))))) + ((q11EdgeS003G035082F04LogUp - q11EdgeS003G035082F04LogDown) / q11EdgeS003G035082F04LogDown)) + ((q11EdgeS003G035082F04LogK : Rat) * L2.hi))) = q11EdgeS003G035082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G035082F04LogValue : QI := ⟨((2108354297799 : Rat) / 549755813888), ((1054177148953 : Rat) / 274877906944)⟩
theorem q11EdgeS003G035082F04LogValue_exact : logI q11EdgeS003G035082F04LogArgument = q11EdgeS003G035082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G035082F04LogArgument q11EdgeS003G035082F04LogK q11EdgeS003G035082F04LogPositive q11EdgeS003G035082F04LogValue q11EdgeS003G035082F04LogK_exact q11EdgeS003G035082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F04LogArgument = N3.frac (1273603695120854334632679604287050928142132201) (27509505230580133188872563402957830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27509505230580133188872563402957830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27509505230580133188872563402957830024999999 rfl
  have hInt7 : (0 : Int) * 27509505230580133188872563402957830025000000 < (1273603695120854334632679604287050928142132201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273603695120854334632679604287050928142132200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G035082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082F04LogPositive.lo = N3.frac (2108354297799) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G035082F04LogPositive.hi = N3.frac (1054177148953) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G035082F04LogValue.lo = N3.frac (2108354297799) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G035082F04LogValue.hi = N3.frac (1054177148953) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2108354297799 : Int) * 549755813888 = (2108354297799 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G035082F04LogPositive.lo = q11EdgeS003G035082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1054177148953 : Int) * 274877906944 = (1054177148953 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G035082F04LogPositive.hi = q11EdgeS003G035082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G035082F04AtanMagnitude : Rat := ((35597485470571795695149 : Rat) / 2534309233950000000000)
def q11EdgeS003G035082F04AtanReduced : Rat := ((2534309233950000000000 : Rat) / 35597485470571795695149)
def q11EdgeS003G035082F04AtanRatio : Rat := ((2534309233950000000000 : Rat) / 35597485470571795695149)
def q11EdgeS003G035082F04AtanDown : Rat := ((39139035163 : Rat) / 549755813888)
def q11EdgeS003G035082F04AtanUp : Rat := ((78278070327 : Rat) / 1099511627776)
def q11EdgeS003G035082F04AtanIndex : Nat := 0
theorem q11EdgeS003G035082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G035082F04AtanArgument = q11EdgeS003G035082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G035082F04AtanArgument = N3.frac (35597485470571795695149) (2534309233950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt5 : (0 : Int) * 2534309233950000000000 ≤ (35597485470571795695149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35597485470571795695149 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G035082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G035082F04AtanMagnitude = N3.frac (35597485470571795695149) (2534309233950000000000) := rfl
  have hInt8 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35597485470571795695149 : Int) * 2534309233950000000000 = (35597485470571795695149 : Int) * 2534309233950000000000 := rfl
  have hBridge11 : q11EdgeS003G035082F04AtanArgument = q11EdgeS003G035082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G035082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G035082F04AtanMagnitude = q11EdgeS003G035082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G035082F04AtanMagnitude = N3.frac (35597485470571795695149) (2534309233950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt5 : (1 : Int) * 2534309233950000000000 < (35597485470571795695149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33063176236621795695148 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G035082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35597485470571795695149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35597485470571795695149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2534309233950000000000 * (35597485470571795695149 : Int) = (2534309233950000000000 : Int) * 1 * (35597485470571795695149 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G035082F04AtanMagnitude) = N3.frac (2534309233950000000000) (35597485470571795695149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G035082F04AtanReduced = N3.frac (2534309233950000000000) (35597485470571795695149) := rfl
  have hInt14 : (35597485470571795695149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (35597485470571795695149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2534309233950000000000 : Int) * 35597485470571795695149 = (2534309233950000000000 : Int) * 35597485470571795695149 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G035082F04AtanMagnitude) = q11EdgeS003G035082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G035082F04AtanIndex_exact : atIdx q11EdgeS003G035082F04AtanReduced = q11EdgeS003G035082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G035082F04AtanReduced = N3.frac (2534309233950000000000) (35597485470571795695149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (35597485470571795695149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35597485470571795695148 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2534309233950000000000 : Int) * 8 < (1 : Int) * 35597485470571795695149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15323011598971795695148 rfl
  have hBridge13 : q11EdgeS003G035082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G035082F04AtanIndex]
theorem q11EdgeS003G035082F04AtanRatio_exact : (q11EdgeS003G035082F04AtanReduced - (q11EdgeS003G035082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G035082F04AtanReduced * ((q11EdgeS003G035082F04AtanIndex : Rat) / 4)) = q11EdgeS003G035082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G035082F04AtanReduced = N3.frac (2534309233950000000000) (35597485470571795695149) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G035082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G035082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G035082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G035082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (35597485470571795695149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35597485470571795695149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2534309233950000000000 : Int) * 1 - (0 : Int) * 35597485470571795695149) * (35597485470571795695149 : Int) = (2534309233950000000000 : Int) * 35597485470571795695149 * 1 := rfl
  have hBridge16 : (q11EdgeS003G035082F04AtanReduced - ((q11EdgeS003G035082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2534309233950000000000) (35597485470571795695149) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (35597485470571795695149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2534309233950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 35597485470571795695149 * 1 := rfl
  have hBridge22 : (q11EdgeS003G035082F04AtanReduced * ((q11EdgeS003G035082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G035082F04AtanReduced * ((q11EdgeS003G035082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (35597485470571795695149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35597485470571795695149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2534309233950000000000 : Int) * 1 * (35597485470571795695149 : Int) = (2534309233950000000000 : Int) * 35597485470571795695149 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082F04AtanReduced - ((q11EdgeS003G035082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082F04AtanReduced * ((q11EdgeS003G035082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2534309233950000000000) (35597485470571795695149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G035082F04AtanRatio = N3.frac (2534309233950000000000) (35597485470571795695149) := rfl
  have hInt35 : (35597485470571795695149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (35597485470571795695149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2534309233950000000000 : Int) * 35597485470571795695149 = (2534309233950000000000 : Int) * 35597485470571795695149 := rfl
  have hBridge38 : ((q11EdgeS003G035082F04AtanReduced - ((q11EdgeS003G035082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082F04AtanReduced * ((q11EdgeS003G035082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G035082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G035082F04AtanDown_exact : rdn q11EdgeS003G035082F04AtanRatio = q11EdgeS003G035082F04AtanDown := by
  have hBridge1 : q11EdgeS003G035082F04AtanRatio = N3.frac (2534309233950000000000) (35597485470571795695149) := rfl
  have hInt2 : 0 < (35597485470571795695149 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (78278070326 : Int) * 35597485470571795695149 ≤ (2534309233950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13929875338222520951426 rfl
  have hInt4 : (2534309233950000000000 : Int) * 1099511627776 < ((78278070326 : Int)+1) * 35597485470571795695149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21667610132349274743722 rfl
  have hBridge5 : (rdn q11EdgeS003G035082F04AtanRatio) = N3.frac (78278070326) 1099511627776 := root129_rdn_cert (78278070326 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082F04AtanDown = N3.frac (39139035163) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78278070326 : Int) * 549755813888 = (39139035163 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G035082F04AtanRatio) = q11EdgeS003G035082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G035082F04AtanUp_exact : rup q11EdgeS003G035082F04AtanRatio = q11EdgeS003G035082F04AtanUp := by
  have hBridge1 : q11EdgeS003G035082F04AtanRatio = N3.frac (2534309233950000000000) (35597485470571795695149) := rfl
  have hInt2 : 0 < (35597485470571795695149 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((78278070327 : Int)-1) * 35597485470571795695149 < (2534309233950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13929875338222520951425 rfl
  have hInt4 : (2534309233950000000000 : Int) * 1099511627776 ≤ (78278070327 : Int) * 35597485470571795695149 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21667610132349274743723 rfl
  have hBridge5 : (rup q11EdgeS003G035082F04AtanRatio) = N3.frac (78278070327) 1099511627776 := root129_rup_cert (78278070327 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082F04AtanUp = N3.frac (78278070327) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78278070327 : Int) * 1099511627776 = (78278070327 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G035082F04AtanRatio) = q11EdgeS003G035082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G035082F04AtanH0 : Rat := ((8723071094321045797236758883631797517075845420924938331985017500540932060748550151658468077620713911936939266140031099997 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G035082F04AtanH1 : Rat := ((9607771372206348779060428026454999473460499794840744852209862136716168055922448756904867902635227 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G035082F04AtanH2 : Rat := ((19062649239110111200335678352822546716484770173470629937546909847610395437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G035082F04AtanH3 : Rat := ((9007539949171241534962429318073054751344924000335 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G035082F04AtanH4 : Rat := ((3310759227278815276512863 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G035082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082F04AtanP1 : Rat := ((1531864073490550436569 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G035082F04AtanP2 : Rat := ((2346607539651062508789672701892036492491761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G035082F04AtanP3 : Rat := ((3594683784573514966524082017068732171364823218098865849185608009 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G035082F04AtanP4 : Rat := ((5506566945147212904396081845556207438898080740144245306621975362169925578926652881121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G035082F04AtanP5 : Rat := ((8435312071541625963264731507400177286413965386259597122287043228795711596003084330635909503096828208113849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G035082F04AtanP6 : Rat := ((12921751511075768556419760361313084416363911002715013155773809197894034786004526958824731785337281920395097311816419615004944081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G035082F04AtanH6_exact : hsum (-q11EdgeS003G035082F04AtanDown ^ 2) 6 0 = q11EdgeS003G035082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G035082F04AtanDown = N3.frac (39139035163) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39139035163 : Int) * (39139035163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1531864073490550436569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F04AtanDown ^ 2) = (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) := pow_two q11EdgeS003G035082F04AtanDown
  have hBridge8 : (q11EdgeS003G035082F04AtanDown ^ 2) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F04AtanDown ^ 2)) = N3.frac (-1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G035082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G035082F04AtanH5_exact : hsum (-q11EdgeS003G035082F04AtanDown ^ 2) 5 1 = q11EdgeS003G035082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G035082F04AtanDown = N3.frac (39139035163) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39139035163 : Int) * (39139035163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1531864073490550436569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F04AtanDown ^ 2) = (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) := pow_two q11EdgeS003G035082F04AtanDown
  have hBridge8 : (q11EdgeS003G035082F04AtanDown ^ 2) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F04AtanDown ^ 2)) = N3.frac (-1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1531864073490550436569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F04AtanDown ^ 2)) * q11EdgeS003G035082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082F04AtanDown ^ 2)) * q11EdgeS003G035082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082F04AtanDown ^ 2)) * q11EdgeS003G035082F04AtanH6)) = q11EdgeS003G035082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F04AtanDown ^ 2) 5 0 q11EdgeS003G035082F04AtanH6 q11EdgeS003G035082F04AtanH5 q11EdgeS003G035082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bb24b403fccfec50 : q11EdgeS003G035082F04AtanH4 = N3.frac (3310759227278815276512863) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G035082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F04AtanH4_exact : hsum (-q11EdgeS003G035082F04AtanDown ^ 2) 4 2 = q11EdgeS003G035082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G035082F04AtanDown = N3.frac (39139035163) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39139035163 : Int) * (39139035163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1531864073490550436569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F04AtanDown ^ 2) = (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) := pow_two q11EdgeS003G035082F04AtanDown
  have hBridge8 : (q11EdgeS003G035082F04AtanDown ^ 2) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F04AtanDown ^ 2)) = N3.frac (-1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F04AtanH4 = N3.frac (3310759227278815276512863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bb24b403fccfec50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1531864073490550436569 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1531864073490550436569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F04AtanDown ^ 2)) * q11EdgeS003G035082F04AtanH5) = N3.frac (-1531864073490550436569) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1531864073490550436569 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3310759227278815276512863 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082F04AtanDown ^ 2)) * q11EdgeS003G035082F04AtanH5)) = N3.frac (3310759227278815276512863) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3310759227278815276512863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3310759227278815276512863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082F04AtanDown ^ 2)) * q11EdgeS003G035082F04AtanH5)) = q11EdgeS003G035082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F04AtanDown ^ 2) 4 1 q11EdgeS003G035082F04AtanH5 q11EdgeS003G035082F04AtanH4 q11EdgeS003G035082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_307e85a53f1e7459 : q11EdgeS003G035082F04AtanH3 = N3.frac (9007539949171241534962429318073054751344924000335) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G035082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F04AtanH3_exact : hsum (-q11EdgeS003G035082F04AtanDown ^ 2) 3 3 = q11EdgeS003G035082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G035082F04AtanDown = N3.frac (39139035163) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39139035163 : Int) * (39139035163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1531864073490550436569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F04AtanDown ^ 2) = (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) := pow_two q11EdgeS003G035082F04AtanDown
  have hBridge8 : (q11EdgeS003G035082F04AtanDown ^ 2) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F04AtanDown ^ 2)) = N3.frac (-1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F04AtanH3 = N3.frac (9007539949171241534962429318073054751344924000335) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_307e85a53f1e7459
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F04AtanH4 = N3.frac (3310759227278815276512863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bb24b403fccfec50
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1531864073490550436569 : Int) * (3310759227278815276512863 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5071633116245753060410083479849490396594087047 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F04AtanDown ^ 2)) * q11EdgeS003G035082F04AtanH4) = N3.frac (-5071633116245753060410083479849490396594087047) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5071633116245753060410083479849490396594087047 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9007539949171241534962429318073054751344924000335 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082F04AtanDown ^ 2)) * q11EdgeS003G035082F04AtanH4)) = N3.frac (9007539949171241534962429318073054751344924000335) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9007539949171241534962429318073054751344924000335 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9007539949171241534962429318073054751344924000335 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082F04AtanDown ^ 2)) * q11EdgeS003G035082F04AtanH4)) = q11EdgeS003G035082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F04AtanDown ^ 2) 3 2 q11EdgeS003G035082F04AtanH4 q11EdgeS003G035082F04AtanH3 q11EdgeS003G035082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5d82d25e26644545 : q11EdgeS003G035082F04AtanH2 = N3.frac (19062649239110111200335678352822546716484770173470629937546909847610395437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G035082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F04AtanH2_exact : hsum (-q11EdgeS003G035082F04AtanDown ^ 2) 2 4 = q11EdgeS003G035082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G035082F04AtanDown = N3.frac (39139035163) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39139035163 : Int) * (39139035163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1531864073490550436569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F04AtanDown ^ 2) = (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) := pow_two q11EdgeS003G035082F04AtanDown
  have hBridge8 : (q11EdgeS003G035082F04AtanDown ^ 2) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F04AtanDown ^ 2)) = N3.frac (-1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F04AtanH2 = N3.frac (19062649239110111200335678352822546716484770173470629937546909847610395437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5d82d25e26644545
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F04AtanH3 = N3.frac (9007539949171241534962429318073054751344924000335) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_307e85a53f1e7459
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1531864073490550436569 : Int) * (9007539949171241534962429318073054751344924000335 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-13798326838666323686692979481873567541940779477136318672721460152250615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F04AtanDown ^ 2)) * q11EdgeS003G035082F04AtanH3) = N3.frac (-13798326838666323686692979481873567541940779477136318672721460152250615) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-13798326838666323686692979481873567541940779477136318672721460152250615 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19062649239110111200335678352822546716484770173470629937546909847610395437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082F04AtanDown ^ 2)) * q11EdgeS003G035082F04AtanH3)) = N3.frac (19062649239110111200335678352822546716484770173470629937546909847610395437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19062649239110111200335678352822546716484770173470629937546909847610395437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19062649239110111200335678352822546716484770173470629937546909847610395437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082F04AtanDown ^ 2)) * q11EdgeS003G035082F04AtanH3)) = q11EdgeS003G035082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F04AtanDown ^ 2) 2 3 q11EdgeS003G035082F04AtanH3 q11EdgeS003G035082F04AtanH2 q11EdgeS003G035082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_15ff4ba6b314c713 : q11EdgeS003G035082F04AtanH1 = N3.frac (9607771372206348779060428026454999473460499794840744852209862136716168055922448756904867902635227) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G035082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F04AtanH1_exact : hsum (-q11EdgeS003G035082F04AtanDown ^ 2) 1 5 = q11EdgeS003G035082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G035082F04AtanDown = N3.frac (39139035163) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39139035163 : Int) * (39139035163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1531864073490550436569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F04AtanDown ^ 2) = (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) := pow_two q11EdgeS003G035082F04AtanDown
  have hBridge8 : (q11EdgeS003G035082F04AtanDown ^ 2) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F04AtanDown ^ 2)) = N3.frac (-1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F04AtanH1 = N3.frac (9607771372206348779060428026454999473460499794840744852209862136716168055922448756904867902635227) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_15ff4ba6b314c713
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F04AtanH2 = N3.frac (19062649239110111200335678352822546716484770173470629937546909847610395437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5d82d25e26644545
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1531864073490550436569 : Int) * (19062649239110111200335678352822546716484770173470629937546909847610395437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-29201387514944756745236311927159481094670999385559637199641992325487347501925599644043075535653 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F04AtanDown ^ 2)) * q11EdgeS003G035082F04AtanH2) = N3.frac (-29201387514944756745236311927159481094670999385559637199641992325487347501925599644043075535653) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-29201387514944756745236311927159481094670999385559637199641992325487347501925599644043075535653 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9607771372206348779060428026454999473460499794840744852209862136716168055922448756904867902635227 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082F04AtanDown ^ 2)) * q11EdgeS003G035082F04AtanH2)) = N3.frac (9607771372206348779060428026454999473460499794840744852209862136716168055922448756904867902635227) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9607771372206348779060428026454999473460499794840744852209862136716168055922448756904867902635227 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9607771372206348779060428026454999473460499794840744852209862136716168055922448756904867902635227 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082F04AtanDown ^ 2)) * q11EdgeS003G035082F04AtanH2)) = q11EdgeS003G035082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F04AtanDown ^ 2) 1 4 q11EdgeS003G035082F04AtanH2 q11EdgeS003G035082F04AtanH1 q11EdgeS003G035082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_16bce6ca52d9e662 : q11EdgeS003G035082F04AtanH0 = N3.frac (8723071094321045797236758883631797517075845420924938331985017500540932060748550151658468077620713911936939266140031099997) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G035082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F04AtanH0_exact : hsum (-q11EdgeS003G035082F04AtanDown ^ 2) 0 6 = q11EdgeS003G035082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G035082F04AtanDown = N3.frac (39139035163) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39139035163 : Int) * (39139035163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1531864073490550436569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F04AtanDown ^ 2) = (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) := pow_two q11EdgeS003G035082F04AtanDown
  have hBridge8 : (q11EdgeS003G035082F04AtanDown ^ 2) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F04AtanDown ^ 2)) = N3.frac (-1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F04AtanH0 = N3.frac (8723071094321045797236758883631797517075845420924938331985017500540932060748550151658468077620713911936939266140031099997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_16bce6ca52d9e662
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F04AtanH1 = N3.frac (9607771372206348779060428026454999473460499794840744852209862136716168055922448756904867902635227) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_15ff4ba6b314c713
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1531864073490550436569 : Int) * (9607771372206348779060428026454999473460499794840744852209862136716168055922448756904867902635227 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-14717799791393912878241048976050280338637559693479121099196044784599199298671273528759607062564980568338556990408416163 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F04AtanDown ^ 2)) * q11EdgeS003G035082F04AtanH1) = N3.frac (-14717799791393912878241048976050280338637559693479121099196044784599199298671273528759607062564980568338556990408416163) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-14717799791393912878241048976050280338637559693479121099196044784599199298671273528759607062564980568338556990408416163 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8723071094321045797236758883631797517075845420924938331985017500540932060748550151658468077620713911936939266140031099997 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082F04AtanDown ^ 2)) * q11EdgeS003G035082F04AtanH1)) = N3.frac (8723071094321045797236758883631797517075845420924938331985017500540932060748550151658468077620713911936939266140031099997) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8723071094321045797236758883631797517075845420924938331985017500540932060748550151658468077620713911936939266140031099997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8723071094321045797236758883631797517075845420924938331985017500540932060748550151658468077620713911936939266140031099997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082F04AtanDown ^ 2)) * q11EdgeS003G035082F04AtanH1)) = q11EdgeS003G035082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F04AtanDown ^ 2) 0 5 q11EdgeS003G035082F04AtanH1 q11EdgeS003G035082F04AtanH0 q11EdgeS003G035082F04AtanH1_exact hBridge33
theorem q11EdgeS003G035082F04AtanP0_exact : (q11EdgeS003G035082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G035082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G035082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1c0e1bbfe6d07bc3 : q11EdgeS003G035082F04AtanP1 = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G035082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F04AtanP1_exact : (q11EdgeS003G035082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G035082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G035082F04AtanP1 = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1c0e1bbfe6d07bc3
  have hBridge2 : q11EdgeS003G035082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082F04AtanDown = N3.frac (39139035163) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39139035163 : Int) * (39139035163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1531864073490550436569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F04AtanDown ^ 2) = (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) := pow_two q11EdgeS003G035082F04AtanDown
  have hBridge10 : (q11EdgeS003G035082F04AtanDown ^ 2) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1531864073490550436569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1531864073490550436569 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F04AtanP0 * (q11EdgeS003G035082F04AtanDown ^ 2)) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1531864073490550436569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1531864073490550436569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F04AtanP0 * (q11EdgeS003G035082F04AtanDown ^ 2)) = q11EdgeS003G035082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F04AtanDown ^ 2) 0 q11EdgeS003G035082F04AtanP0 q11EdgeS003G035082F04AtanP1 q11EdgeS003G035082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_491aef88070535c8 : q11EdgeS003G035082F04AtanP2 = N3.frac (2346607539651062508789672701892036492491761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G035082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F04AtanP2_exact : (q11EdgeS003G035082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G035082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G035082F04AtanP2 = N3.frac (2346607539651062508789672701892036492491761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_491aef88070535c8
  have hBridge2 : q11EdgeS003G035082F04AtanP1 = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1c0e1bbfe6d07bc3
  have hBridge3 : q11EdgeS003G035082F04AtanDown = N3.frac (39139035163) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39139035163 : Int) * (39139035163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1531864073490550436569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F04AtanDown ^ 2) = (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) := pow_two q11EdgeS003G035082F04AtanDown
  have hBridge10 : (q11EdgeS003G035082F04AtanDown ^ 2) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1531864073490550436569 : Int) * (1531864073490550436569 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2346607539651062508789672701892036492491761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F04AtanP1 * (q11EdgeS003G035082F04AtanDown ^ 2)) = N3.frac (2346607539651062508789672701892036492491761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2346607539651062508789672701892036492491761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2346607539651062508789672701892036492491761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F04AtanP1 * (q11EdgeS003G035082F04AtanDown ^ 2)) = q11EdgeS003G035082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F04AtanDown ^ 2) 1 q11EdgeS003G035082F04AtanP1 q11EdgeS003G035082F04AtanP2 q11EdgeS003G035082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6e54e061c3330f33 : q11EdgeS003G035082F04AtanP3 = N3.frac (3594683784573514966524082017068732171364823218098865849185608009) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G035082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F04AtanP3_exact : (q11EdgeS003G035082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G035082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G035082F04AtanP3 = N3.frac (3594683784573514966524082017068732171364823218098865849185608009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6e54e061c3330f33
  have hBridge2 : q11EdgeS003G035082F04AtanP2 = N3.frac (2346607539651062508789672701892036492491761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_491aef88070535c8
  have hBridge3 : q11EdgeS003G035082F04AtanDown = N3.frac (39139035163) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39139035163 : Int) * (39139035163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1531864073490550436569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F04AtanDown ^ 2) = (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) := pow_two q11EdgeS003G035082F04AtanDown
  have hBridge10 : (q11EdgeS003G035082F04AtanDown ^ 2) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2346607539651062508789672701892036492491761 : Int) * (1531864073490550436569 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3594683784573514966524082017068732171364823218098865849185608009 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F04AtanP2 * (q11EdgeS003G035082F04AtanDown ^ 2)) = N3.frac (3594683784573514966524082017068732171364823218098865849185608009) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3594683784573514966524082017068732171364823218098865849185608009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3594683784573514966524082017068732171364823218098865849185608009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F04AtanP2 * (q11EdgeS003G035082F04AtanDown ^ 2)) = q11EdgeS003G035082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F04AtanDown ^ 2) 2 q11EdgeS003G035082F04AtanP2 q11EdgeS003G035082F04AtanP3 q11EdgeS003G035082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_afd2e0fa308a71f8 : q11EdgeS003G035082F04AtanP4 = N3.frac (5506566945147212904396081845556207438898080740144245306621975362169925578926652881121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G035082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F04AtanP4_exact : (q11EdgeS003G035082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G035082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G035082F04AtanP4 = N3.frac (5506566945147212904396081845556207438898080740144245306621975362169925578926652881121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_afd2e0fa308a71f8
  have hBridge2 : q11EdgeS003G035082F04AtanP3 = N3.frac (3594683784573514966524082017068732171364823218098865849185608009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6e54e061c3330f33
  have hBridge3 : q11EdgeS003G035082F04AtanDown = N3.frac (39139035163) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39139035163 : Int) * (39139035163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1531864073490550436569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F04AtanDown ^ 2) = (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) := pow_two q11EdgeS003G035082F04AtanDown
  have hBridge10 : (q11EdgeS003G035082F04AtanDown ^ 2) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3594683784573514966524082017068732171364823218098865849185608009 : Int) * (1531864073490550436569 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5506566945147212904396081845556207438898080740144245306621975362169925578926652881121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F04AtanP3 * (q11EdgeS003G035082F04AtanDown ^ 2)) = N3.frac (5506566945147212904396081845556207438898080740144245306621975362169925578926652881121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5506566945147212904396081845556207438898080740144245306621975362169925578926652881121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5506566945147212904396081845556207438898080740144245306621975362169925578926652881121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F04AtanP3 * (q11EdgeS003G035082F04AtanDown ^ 2)) = q11EdgeS003G035082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F04AtanDown ^ 2) 3 q11EdgeS003G035082F04AtanP3 q11EdgeS003G035082F04AtanP4 q11EdgeS003G035082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_88402c96382c3fcc : q11EdgeS003G035082F04AtanP5 = N3.frac (8435312071541625963264731507400177286413965386259597122287043228795711596003084330635909503096828208113849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G035082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F04AtanP5_exact : (q11EdgeS003G035082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G035082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G035082F04AtanP5 = N3.frac (8435312071541625963264731507400177286413965386259597122287043228795711596003084330635909503096828208113849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_88402c96382c3fcc
  have hBridge2 : q11EdgeS003G035082F04AtanP4 = N3.frac (5506566945147212904396081845556207438898080740144245306621975362169925578926652881121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_afd2e0fa308a71f8
  have hBridge3 : q11EdgeS003G035082F04AtanDown = N3.frac (39139035163) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39139035163 : Int) * (39139035163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1531864073490550436569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F04AtanDown ^ 2) = (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) := pow_two q11EdgeS003G035082F04AtanDown
  have hBridge10 : (q11EdgeS003G035082F04AtanDown ^ 2) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5506566945147212904396081845556207438898080740144245306621975362169925578926652881121 : Int) * (1531864073490550436569 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (8435312071541625963264731507400177286413965386259597122287043228795711596003084330635909503096828208113849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F04AtanP4 * (q11EdgeS003G035082F04AtanDown ^ 2)) = N3.frac (8435312071541625963264731507400177286413965386259597122287043228795711596003084330635909503096828208113849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8435312071541625963264731507400177286413965386259597122287043228795711596003084330635909503096828208113849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (8435312071541625963264731507400177286413965386259597122287043228795711596003084330635909503096828208113849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F04AtanP4 * (q11EdgeS003G035082F04AtanDown ^ 2)) = q11EdgeS003G035082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F04AtanDown ^ 2) 4 q11EdgeS003G035082F04AtanP4 q11EdgeS003G035082F04AtanP5 q11EdgeS003G035082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c2a1164c7891092d : q11EdgeS003G035082F04AtanP6 = N3.frac (12921751511075768556419760361313084416363911002715013155773809197894034786004526958824731785337281920395097311816419615004944081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G035082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F04AtanP6_exact : (q11EdgeS003G035082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G035082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G035082F04AtanP6 = N3.frac (12921751511075768556419760361313084416363911002715013155773809197894034786004526958824731785337281920395097311816419615004944081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c2a1164c7891092d
  have hBridge2 : q11EdgeS003G035082F04AtanP5 = N3.frac (8435312071541625963264731507400177286413965386259597122287043228795711596003084330635909503096828208113849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_88402c96382c3fcc
  have hBridge3 : q11EdgeS003G035082F04AtanDown = N3.frac (39139035163) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39139035163 : Int) * (39139035163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1531864073490550436569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F04AtanDown ^ 2) = (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanDown) := pow_two q11EdgeS003G035082F04AtanDown
  have hBridge10 : (q11EdgeS003G035082F04AtanDown ^ 2) = N3.frac (1531864073490550436569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8435312071541625963264731507400177286413965386259597122287043228795711596003084330635909503096828208113849 : Int) * (1531864073490550436569 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (12921751511075768556419760361313084416363911002715013155773809197894034786004526958824731785337281920395097311816419615004944081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F04AtanP5 * (q11EdgeS003G035082F04AtanDown ^ 2)) = N3.frac (12921751511075768556419760361313084416363911002715013155773809197894034786004526958824731785337281920395097311816419615004944081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12921751511075768556419760361313084416363911002715013155773809197894034786004526958824731785337281920395097311816419615004944081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (12921751511075768556419760361313084416363911002715013155773809197894034786004526958824731785337281920395097311816419615004944081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F04AtanP5 * (q11EdgeS003G035082F04AtanDown ^ 2)) = q11EdgeS003G035082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F04AtanDown ^ 2) 5 q11EdgeS003G035082F04AtanP5 q11EdgeS003G035082F04AtanP6 q11EdgeS003G035082F04AtanP5_exact hBridge19
def q11EdgeS003G035082F04AtanSeries : QI := ⟨((1341413094798933662699512139594714789075918442678298005706222992174862473906627622721653427923876764860962004253088109227093180540110585947735843318830746397 : Rat) / (45045 * 2 ^ 507)), ((1341413094816102592737283422052937962928953041914703976967047703641699176545590807910289737483844941220051014792411426928602852127220086446192142990187934947 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G035082F04AtanShifted : QI := ⟨((1341413094798933662699512139594714789075918442678298005706222992174862473906627622721653427923876764860962004253088109227093180540110585947735843318830746397 : Rat) / (45045 * 2 ^ 507)), ((1341413094816102592737283422052937962928953041914703976967047703641699176545590807910289737483844941220051014792411426928602852127220086446192142990187934947 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G035082F04AtanPositive : QI := ⟨((539877783157602948715746239120765153158964556883204689352594636430726066223351045750212209235611169217737108659455118826227007745003452218530667975281509276517118401663721 : Rat) / (859165191650390625 * 2 ^ 507)), ((539877783157930420069890129608724814043731533094148091866103391956006122391755035453985824720797922646518767354236772105859216638330900191277837891756179865377740759149847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G035082F04AtanValue : QI := ⟨((412240651563 : Rat) / 274877906944), ((824481303127 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_de71b203009458d6 : q11EdgeS003G035082F04AtanSeries.lo = N3.frac (1341413094798933662699512139594714789075918442678298005706222992174862473906627622721653427923876764860962004253088109227093180540110585947735843318830746397) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G035082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df96122b3833c6e9 : q11EdgeS003G035082F04AtanSeries.hi = N3.frac (1341413094816102592737283422052937962928953041914703976967047703641699176545590807910289737483844941220051014792411426928602852127220086446192142990187934947) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G035082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F04AtanSeries_exact : atser q11EdgeS003G035082F04AtanRatio = q11EdgeS003G035082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G035082F04AtanRatio q11EdgeS003G035082F04AtanDown q11EdgeS003G035082F04AtanUp q11EdgeS003G035082F04AtanH0 q11EdgeS003G035082F04AtanP6 q11EdgeS003G035082F04AtanSeries
    q11EdgeS003G035082F04AtanDown_exact q11EdgeS003G035082F04AtanUp_exact q11EdgeS003G035082F04AtanH0_exact q11EdgeS003G035082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F04AtanDown = N3.frac (39139035163) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G035082F04AtanUp = N3.frac (78278070327) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G035082F04AtanH0 = N3.frac (8723071094321045797236758883631797517075845420924938331985017500540932060748550151658468077620713911936939266140031099997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_16bce6ca52d9e662
  have hBridge7 : q11EdgeS003G035082F04AtanP6 = N3.frac (12921751511075768556419760361313084416363911002715013155773809197894034786004526958824731785337281920395097311816419615004944081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c2a1164c7891092d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (39139035163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39139035163 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G035082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (39139035163 : Int) * (8723071094321045797236758883631797517075845420924938331985017500540932060748550151658468077620713911936939266140031099997 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (341412586289980301068982874182617548165727606867533697359168167542841911446431556487029764856710135176463151376050092504696152194511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanH0) = N3.frac (341412586289980301068982874182617548165727606867533697359168167542841911446431556487029764856710135176463151376050092504696152194511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (39139035163 : Int) * (12921751511075768556419760361313084416363911002715013155773809197894034786004526958824731785337281920395097311816419615004944081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (505744886759542889486962750169466395824054445339465488371838714670827453037376360918622630500359644897187880539989622712441428805107720203 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanP6) = N3.frac (505744886759542889486962750169466395824054445339465488371838714670827453037376360918622630500359644897187880539989622712441428805107720203) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (505744886759542889486962750169466395824054445339465488371838714670827453037376360918622630500359644897187880539989622712441428805107720203 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (505744886759542889486962750169466395824054445339465488371838714670827453037376360918622630500359644897187880539989622712441428805107720203 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanP6) / (13 : Rat)) = N3.frac (505744886759542889486962750169466395824054445339465488371838714670827453037376360918622630500359644897187880539989622712441428805107720203) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((341412586289980301068982874182617548165727606867533697359168167542841911446431556487029764856710135176463151376050092504696152194511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (505744886759542889486962750169466395824054445339465488371838714670827453037376360918622630500359644897187880539989622712441428805107720203 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1341413094798933662699512139594714789075918442678298005706222992174862473906627622721653427923876764860962004253088109227093180540110585947735843318830746397 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanH0) - ((q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanP6) / (13 : Rat))) = N3.frac (1341413094798933662699512139594714789075918442678298005706222992174862473906627622721653427923876764860962004253088109227093180540110585947735843318830746397) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((341412586289980301068982874182617548165727606867533697359168167542841911446431556487029764856710135176463151376050092504696152194511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (505744886759542889486962750169466395824054445339465488371838714670827453037376360918622630500359644897187880539989622712441428805107720203 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1341413094798937167511577383226938933727777117080421066403529194670696890748920291555902976942057930915791371745427246739105322668195983166837462715331753187 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanH0) + ((q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanP6) / (13 : Rat))) = N3.frac (1341413094798937167511577383226938933727777117080421066403529194670696890748920291555902976942057930915791371745427246739105322668195983166837462715331753187) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((78278070327 : Int) * 549755813888 - (39139035163 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G035082F04AtanUp - q11EdgeS003G035082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1341413094798937167511577383226938933727777117080421066403529194670696890748920291555902976942057930915791371745427246739105322668195983166837462715331753187 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1341413094816102592737283422052937962928953041914703976967047703641699176545590807910289737483844941220051014792411426928602852127220086446192142990187934947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanH0) + ((q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G035082F04AtanUp - q11EdgeS003G035082F04AtanDown)) = N3.frac (1341413094816102592737283422052937962928953041914703976967047703641699176545590807910289737483844941220051014792411426928602852127220086446192142990187934947) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G035082F04AtanSeries.lo = N3.frac (1341413094798933662699512139594714789075918442678298005706222992174862473906627622721653427923876764860962004253088109227093180540110585947735843318830746397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de71b203009458d6
  have hBridge52 : q11EdgeS003G035082F04AtanSeries.hi = N3.frac (1341413094816102592737283422052937962928953041914703976967047703641699176545590807910289737483844941220051014792411426928602852127220086446192142990187934947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df96122b3833c6e9
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1341413094798933662699512139594714789075918442678298005706222992174862473906627622721653427923876764860962004253088109227093180540110585947735843318830746397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1341413094798933662699512139594714789075918442678298005706222992174862473906627622721653427923876764860962004253088109227093180540110585947735843318830746397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanH0) - ((q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanP6) / (13 : Rat))) = q11EdgeS003G035082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1341413094816102592737283422052937962928953041914703976967047703641699176545590807910289737483844941220051014792411426928602852127220086446192142990187934947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1341413094816102592737283422052937962928953041914703976967047703641699176545590807910289737483844941220051014792411426928602852127220086446192142990187934947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanH0) + ((q11EdgeS003G035082F04AtanDown * q11EdgeS003G035082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G035082F04AtanUp - q11EdgeS003G035082F04AtanDown)) = q11EdgeS003G035082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_778fa02072d8f7bf : q11EdgeS003G035082F04AtanShifted.lo = N3.frac (1341413094798933662699512139594714789075918442678298005706222992174862473906627622721653427923876764860962004253088109227093180540110585947735843318830746397) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G035082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce6a6e41cb3d1e7e : q11EdgeS003G035082F04AtanShifted.hi = N3.frac (1341413094816102592737283422052937962928953041914703976967047703641699176545590807910289737483844941220051014792411426928602852127220086446192142990187934947) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G035082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F04AtanShifted_exact : atanS q11EdgeS003G035082F04AtanReduced = q11EdgeS003G035082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G035082F04AtanReduced q11EdgeS003G035082F04AtanRatio q11EdgeS003G035082F04AtanIndex q11EdgeS003G035082F04AtanSeries q11EdgeS003G035082F04AtanShifted
    q11EdgeS003G035082F04AtanIndex_exact q11EdgeS003G035082F04AtanRatio_exact q11EdgeS003G035082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F04AtanSeries.lo = N3.frac (1341413094798933662699512139594714789075918442678298005706222992174862473906627622721653427923876764860962004253088109227093180540110585947735843318830746397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de71b203009458d6
  have hBridge5 : q11EdgeS003G035082F04AtanSeries.hi = N3.frac (1341413094816102592737283422052937962928953041914703976967047703641699176545590807910289737483844941220051014792411426928602852127220086446192142990187934947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df96122b3833c6e9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1341413094798933662699512139594714789075918442678298005706222992174862473906627622721653427923876764860962004253088109227093180540110585947735843318830746397 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1341413094798933662699512139594714789075918442678298005706222992174862473906627622721653427923876764860962004253088109227093180540110585947735843318830746397 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G035082F04AtanSeries.lo) = N3.frac (1341413094798933662699512139594714789075918442678298005706222992174862473906627622721653427923876764860962004253088109227093180540110585947735843318830746397) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1341413094816102592737283422052937962928953041914703976967047703641699176545590807910289737483844941220051014792411426928602852127220086446192142990187934947 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1341413094816102592737283422052937962928953041914703976967047703641699176545590807910289737483844941220051014792411426928602852127220086446192142990187934947 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G035082F04AtanSeries.hi) = N3.frac (1341413094816102592737283422052937962928953041914703976967047703641699176545590807910289737483844941220051014792411426928602852127220086446192142990187934947) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G035082F04AtanShifted.lo = N3.frac (1341413094798933662699512139594714789075918442678298005706222992174862473906627622721653427923876764860962004253088109227093180540110585947735843318830746397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_778fa02072d8f7bf
  have hBridge17 : q11EdgeS003G035082F04AtanShifted.hi = N3.frac (1341413094816102592737283422052937962928953041914703976967047703641699176545590807910289737483844941220051014792411426928602852127220086446192142990187934947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce6a6e41cb3d1e7e
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1341413094798933662699512139594714789075918442678298005706222992174862473906627622721653427923876764860962004253088109227093180540110585947735843318830746397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1341413094798933662699512139594714789075918442678298005706222992174862473906627622721653427923876764860962004253088109227093180540110585947735843318830746397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G035082F04AtanSeries.lo) = q11EdgeS003G035082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1341413094816102592737283422052937962928953041914703976967047703641699176545590807910289737483844941220051014792411426928602852127220086446192142990187934947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1341413094816102592737283422052937962928953041914703976967047703641699176545590807910289737483844941220051014792411426928602852127220086446192142990187934947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G035082F04AtanSeries.hi) = q11EdgeS003G035082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G035082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fb89f020c58aedf3 : q11EdgeS003G035082F04AtanPositive.lo = N3.frac (539877783157602948715746239120765153158964556883204689352594636430726066223351045750212209235611169217737108659455118826227007745003452218530667975281509276517118401663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G035082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ccc17bc724e2568 : q11EdgeS003G035082F04AtanPositive.hi = N3.frac (539877783157930420069890129608724814043731533094148091866103391956006122391755035453985824720797922646518767354236772105859216638330900191277837891756179865377740759149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G035082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F04AtanPositive_exact : atanP q11EdgeS003G035082F04AtanMagnitude = q11EdgeS003G035082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G035082F04AtanMagnitude q11EdgeS003G035082F04AtanReduced q11EdgeS003G035082F04AtanShifted q11EdgeS003G035082F04AtanPositive
    q11EdgeS003G035082F04AtanReduced_exact q11EdgeS003G035082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F04AtanMagnitude = N3.frac (35597485470571795695149) (2534309233950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt7 : (1 : Int) * 2534309233950000000000 < (35597485470571795695149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33063176236621795695148 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G035082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G035082F04AtanShifted.lo = N3.frac (1341413094798933662699512139594714789075918442678298005706222992174862473906627622721653427923876764860962004253088109227093180540110585947735843318830746397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_778fa02072d8f7bf
  have hBridge24 : q11EdgeS003G035082F04AtanShifted.hi = N3.frac (1341413094816102592737283422052937962928953041914703976967047703641699176545590807910289737483844941220051014792411426928602852127220086446192142990187934947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce6a6e41cb3d1e7e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1341413094816102592737283422052937962928953041914703976967047703641699176545590807910289737483844941220051014792411426928602852127220086446192142990187934947 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (539877783157602948715746239120765153158964556883204689352594636430726066223351045750212209235611169217737108659455118826227007745003452218530667975281509276517118401663721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082F04AtanShifted.hi) = N3.frac (539877783157602948715746239120765153158964556883204689352594636430726066223351045750212209235611169217737108659455118826227007745003452218530667975281509276517118401663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1341413094798933662699512139594714789075918442678298005706222992174862473906627622721653427923876764860962004253088109227093180540110585947735843318830746397 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (539877783157930420069890129608724814043731533094148091866103391956006122391755035453985824720797922646518767354236772105859216638330900191277837891756179865377740759149847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082F04AtanShifted.lo) = N3.frac (539877783157930420069890129608724814043731533094148091866103391956006122391755035453985824720797922646518767354236772105859216638330900191277837891756179865377740759149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G035082F04AtanPositive.lo = N3.frac (539877783157602948715746239120765153158964556883204689352594636430726066223351045750212209235611169217737108659455118826227007745003452218530667975281509276517118401663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fb89f020c58aedf3
  have hBridge46 : q11EdgeS003G035082F04AtanPositive.hi = N3.frac (539877783157930420069890129608724814043731533094148091866103391956006122391755035453985824720797922646518767354236772105859216638330900191277837891756179865377740759149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ccc17bc724e2568
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (539877783157602948715746239120765153158964556883204689352594636430726066223351045750212209235611169217737108659455118826227007745003452218530667975281509276517118401663721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (539877783157602948715746239120765153158964556883204689352594636430726066223351045750212209235611169217737108659455118826227007745003452218530667975281509276517118401663721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082F04AtanShifted.hi) = q11EdgeS003G035082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (539877783157930420069890129608724814043731533094148091866103391956006122391755035453985824720797922646518767354236772105859216638330900191277837891756179865377740759149847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (539877783157930420069890129608724814043731533094148091866103391956006122391755035453985824720797922646518767354236772105859216638330900191277837891756179865377740759149847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082F04AtanShifted.lo) = q11EdgeS003G035082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G035082F04AtanValue_exact : atanI q11EdgeS003G035082F04AtanArgument = q11EdgeS003G035082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G035082F04AtanArgument q11EdgeS003G035082F04AtanMagnitude q11EdgeS003G035082F04AtanPositive q11EdgeS003G035082F04AtanValue
    q11EdgeS003G035082F04AtanMagnitude_exact q11EdgeS003G035082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F04AtanArgument = N3.frac (35597485470571795695149) (2534309233950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt7 : (0 : Int) * 2534309233950000000000 ≤ (35597485470571795695149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35597485470571795695149 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G035082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082F04AtanPositive.lo = N3.frac (539877783157602948715746239120765153158964556883204689352594636430726066223351045750212209235611169217737108659455118826227007745003452218530667975281509276517118401663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fb89f020c58aedf3
  have hBridge10 : q11EdgeS003G035082F04AtanPositive.hi = N3.frac (539877783157930420069890129608724814043731533094148091866103391956006122391755035453985824720797922646518767354236772105859216638330900191277837891756179865377740759149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ccc17bc724e2568
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1648962606252 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (539877783157602948715746239120765153158964556883204689352594636430726066223351045750212209235611169217737108659455118826227007745003452218530667975281509276517118401663721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 194581066807349449522999177670747647523358728558305231704141100842116526693297648426819206505322378111895341083290441336978354027899245285392096410430545742201263275114496 rfl
  have hInt13 : (539877783157602948715746239120765153158964556883204689352594636430726066223351045750212209235611169217737108659455118826227007745003452218530667975281509276517118401663721 : Int) * 1099511627776 < ((1648962606252 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 165403991622049257837215983202297283657302015982734449551412755788475140443051388010477915830664811240794333444360787663534808377153019192359816493044654257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G035082F04AtanPositive.lo) = N3.frac (1648962606252) 1099511627776 := root129_rdn_cert (1648962606252 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1648962606254 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (539877783157930420069890129608724814043731533094148091866103391956006122391755035453985824720797922646518767354236772105859216638330900191277837891756179865377740759149847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 194654570022710735504793685232797092486547226253247167277295720202105158725820623907929362001806028751844820944498119237391057118039062167963202138490687210190240871350271 rfl
  have hInt17 : (539877783157930420069890129608724814043731533094148091866103391956006122391755035453985824720797922646518767354236772105859216638330900191277837891756179865377740759149847 : Int) * 1099511627776 ≤ (1648962606254 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 165330488406687971855421475640247838694113518287792513978258136428486508410528412529367760334181160600844853583153109763122105287013202309788710764984512789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G035082F04AtanPositive.hi) = N3.frac (1648962606254) 1099511627776 := root129_rup_cert (1648962606254 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G035082F04AtanValue.lo = N3.frac (412240651563) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G035082F04AtanValue.hi = N3.frac (824481303127) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1648962606252 : Int) * 274877906944 = (412240651563 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G035082F04AtanPositive.lo) = q11EdgeS003G035082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1648962606254 : Int) * 549755813888 = (824481303127 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G035082F04AtanPositive.hi) = q11EdgeS003G035082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G035082F04 : EV := ⟨⟨((1910944813699 : Rat) / 274877906944), ((1910944813881 : Rat) / 274877906944)⟩, ⟨((2108354297799 : Rat) / 1099511627776), ((1054177148953 : Rat) / 549755813888)⟩, ⟨((412240651563 : Rat) / 274877906944), ((824481303127 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G035082F04AtU_exact : edge q11EdgeS003G035082F04U q11EdgeS003G035082Y = q11EdgeS003G035082F04 := by
  refine q11Edge082_exact q11EdgeS003G035082F04U q11EdgeS003G035082Y q11EdgeS003G035082F04LogArgument q11EdgeS003G035082F04AtanArgument q11EdgeS003G035082F04LogValue q11EdgeS003G035082F04AtanValue q11EdgeS003G035082F04
    q11EdgeS003G035082F04LogArgument_exact q11EdgeS003G035082F04AtanArgument_exact q11EdgeS003G035082F04LogValue_exact q11EdgeS003G035082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F04U = N3.frac (35597485470571795695149) (5244950450726883005000) := rfl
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
  have hInt18 : (0 : Int) * 5244950450726883005000 ≤ (35597485470571795695149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35597485470571795695149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G035082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1048990090145376601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048990090145376600 rfl
  have hInt22 : (0 : Int) * 1048990090145376601 ≤ (506861846790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506861846790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G035082F04LogValue.lo = N3.frac (2108354297799) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G035082F04LogValue.hi = N3.frac (1054177148953) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2108354297799 : Int) * (1099511627776 : Int) = (2108354297799 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F04LogValue.lo) = N3.frac (2108354297799) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1054177148953 : Int) * (549755813888 : Int) = (1054177148953 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F04LogValue.hi) = N3.frac (1054177148953) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G035082F04AtanValue.lo = N3.frac (412240651563) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G035082F04AtanValue.hi = N3.frac (824481303127) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2108354297799 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1008842670023 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F04LogValue.lo) - (1 : Rat)) = N3.frac (1008842670023) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (35597485470571795695149 : Int) * (1008842670023 : Int) * (5766884007683180015230260346880000 : Int) = (35912262288236598961611774508818427 : Int) * 5244950450726883005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F04LogValue.lo) - (1 : Rat))) = N3.frac (35912262288236598961611774508818427) (5766884007683180015230260346880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2252689065501242193449320448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (506861846790000000 : Int) * (412240651563 : Int) * (2252689065501242193449320448 : Int) = (1632414515415117812756015625 : Int) * 1048990090145376601 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G035082Y * q11EdgeS003G035082F04AtanValue.lo) = N3.frac (1632414515415117812756015625) (2252689065501242193449320448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2252689065501242193449320448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((35912262288236598961611774508818427 : Int) * 2252689065501242193449320448 + (1632414515415117812756015625 : Int) * 5766884007683180015230260346880000) * (5766884007683180015230260346880000 : Int) = (40091243447699300562267174508818427 : Int) * 5766884007683180015230260346880000 * 2252689065501242193449320448 := rfl
  have hBridge57 : ((q11EdgeS003G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F04AtanValue.lo)) = N3.frac (40091243447699300562267174508818427) (5766884007683180015230260346880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1054177148953 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (504421335065 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F04LogValue.hi) - (1 : Rat)) = N3.frac (504421335065) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (576688400768318001523026034688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (35597485470571795695149 : Int) * (504421335065 : Int) * (576688400768318001523026034688000 : Int) = (3591226229204552990696295664819937 : Int) * 5244950450726883005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F04LogValue.hi) - (1 : Rat))) = N3.frac (3591226229204552990696295664819937) (576688400768318001523026034688000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4505378131002484386898640896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (506861846790000000 : Int) * (824481303127 : Int) * (4505378131002484386898640896 : Int) = (3264829030834195483690078125 : Int) * 1048990090145376601 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G035082Y * q11EdgeS003G035082F04AtanValue.hi) = N3.frac (3264829030834195483690078125) (4505378131002484386898640896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (576688400768318001523026034688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4505378131002484386898640896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (576688400768318001523026034688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3591226229204552990696295664819937 : Int) * 4505378131002484386898640896 + (3264829030834195483690078125 : Int) * 576688400768318001523026034688000) * (576688400768318001523026034688000 : Int) = (4009124345151330012608625664819937 : Int) * 576688400768318001523026034688000 * 4505378131002484386898640896 := rfl
  have hBridge77 : ((q11EdgeS003G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F04AtanValue.hi)) = N3.frac (4009124345151330012608625664819937) (576688400768318001523026034688000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5766884007683180015230260346880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7643779254796 : Int) * 5766884007683180015230260346880000 ≤ (40091243447699300562267174508818427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 244608114773724579727073557348352 rfl
  have hInt80 : (40091243447699300562267174508818427 : Int) * 1099511627776 < ((7643779254796 : Int)+1) * 5766884007683180015230260346880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5522275892909455435503186789531647 rfl
  have hBridge81 : (rdn ((q11EdgeS003G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F04AtanValue.lo))) = N3.frac (7643779254796) 1099511627776 := root129_rdn_cert (7643779254796 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (576688400768318001523026034688000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7643779255524 : Int)-1) * 576688400768318001523026034688000 < (4009124345151330012608625664819937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125680328077485174831695225946111 rfl
  have hInt84 : (4009124345151330012608625664819937 : Int) * 1099511627776 ≤ (7643779255524 : Int) * 576688400768318001523026034688000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 451008072690832826691330808741888 rfl
  have hBridge85 : (rup ((q11EdgeS003G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F04AtanValue.hi))) = N3.frac (7643779255524) 1099511627776 := root129_rup_cert (7643779255524 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G035082F04.g.lo = N3.frac (1910944813699) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7643779254796 : Int) * 274877906944 = (1910944813699 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F04AtanValue.lo))) = q11EdgeS003G035082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G035082F04.g.hi = N3.frac (1910944813881) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7643779255524 : Int) * 274877906944 = (1910944813881 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F04AtanValue.hi))) = q11EdgeS003G035082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G035082F04.l.lo = N3.frac (2108354297799) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2108354297799 : Int) * 1099511627776 = (2108354297799 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F04LogValue.lo) = q11EdgeS003G035082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G035082F04.l.hi = N3.frac (1054177148953) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1054177148953 : Int) * 549755813888 = (1054177148953 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F04LogValue.hi) = q11EdgeS003G035082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G035082F04.a.lo = N3.frac (412240651563) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (412240651563 : Int) * 274877906944 = (412240651563 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G035082F04AtanValue.lo = q11EdgeS003G035082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G035082F04.a.hi = N3.frac (824481303127) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (824481303127 : Int) * 549755813888 = (824481303127 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G035082F04AtanValue.hi = q11EdgeS003G035082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G035082F04_exact : edge (q11EdgeS003G035082X + frequencyEdge 4) q11EdgeS003G035082Y = q11EdgeS003G035082F04 := by
  rw [q11EdgeS003G035082F04U_exact]
  exact q11EdgeS003G035082F04AtU_exact

end Li2Lean.P0.Q11Data
end
