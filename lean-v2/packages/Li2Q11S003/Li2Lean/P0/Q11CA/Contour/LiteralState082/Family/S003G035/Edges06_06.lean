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
def q11EdgeS003G035082P06U : Rat := ((6750257991573939167649 : Rat) / 5244950450726883005000)
def q11EdgeS003G035082P06LogArgument : Rat := ((51988706246092066819473008034479626928187201 : Rat) / 27509505230580133188872563402957830025000000)
def q11EdgeS003G035082P06AtanArgument : Rat := ((2250085997191313055883 : Rat) / 844769744650000000000)
theorem q11EdgeS003G035082P06U_exact : q11EdgeS003G035082X - pinnedEdge 6 = q11EdgeS003G035082P06U := by
  have hBridge1 : q11EdgeS003G035082X = N3.frac (11995208442300822172649) (5244950450726883005000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11995208442300822172649 : Int) * 32 - (32 : Int) * 5244950450726883005000) * (5244950450726883005000 : Int) = (6750257991573939167649 : Int) * 5244950450726883005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G035082X - pinnedEdge 6) = N3.frac (6750257991573939167649) (5244950450726883005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G035082P06U = N3.frac (6750257991573939167649) (5244950450726883005000) := rfl
  have hInt9 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6750257991573939167649 : Int) * 5244950450726883005000 = (6750257991573939167649 : Int) * 5244950450726883005000 := rfl
  have hBridge12 : (q11EdgeS003G035082X - pinnedEdge 6) = q11EdgeS003G035082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G035082P06LogArgument_exact : q11EdgeS003G035082P06U ^ 2 + q11EdgeS003G035082Y ^ 2 = q11EdgeS003G035082P06LogArgument := by
  have hBridge1 : q11EdgeS003G035082P06U = N3.frac (6750257991573939167649) (5244950450726883005000) := rfl
  have hInt2 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6750257991573939167649 : Int) * (6750257991573939167649 : Int) * (27509505230580133188872563402957830025000000 : Int) = (45565982952807830986870508034479626928187201 : Int) * 5244950450726883005000 * 5244950450726883005000 := rfl
  have hBridge6 : (q11EdgeS003G035082P06U * q11EdgeS003G035082P06U) = N3.frac (45565982952807830986870508034479626928187201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P06U ^ 2) = (q11EdgeS003G035082P06U * q11EdgeS003G035082P06U) := pow_two q11EdgeS003G035082P06U
  have hBridge8 : (q11EdgeS003G035082P06U ^ 2) = N3.frac (45565982952807830986870508034479626928187201) (27509505230580133188872563402957830025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((45565982952807830986870508034479626928187201 : Int) * 1100380209223205327554902536118313201 + (256908931731369433304100000000000000 : Int) * 27509505230580133188872563402957830025000000) * (27509505230580133188872563402957830025000000 : Int) = (51988706246092066819473008034479626928187201 : Int) * 27509505230580133188872563402957830025000000 * 1100380209223205327554902536118313201 := rfl
  have hBridge21 : ((q11EdgeS003G035082P06U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = N3.frac (51988706246092066819473008034479626928187201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G035082P06LogArgument = N3.frac (51988706246092066819473008034479626928187201) (27509505230580133188872563402957830025000000) := rfl
  have hInt23 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51988706246092066819473008034479626928187201 : Int) * 27509505230580133188872563402957830025000000 = (51988706246092066819473008034479626928187201 : Int) * 27509505230580133188872563402957830025000000 := rfl
  have hBridge26 : ((q11EdgeS003G035082P06U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = q11EdgeS003G035082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G035082P06AtanArgument_exact : q11EdgeS003G035082P06U / q11EdgeS003G035082Y = q11EdgeS003G035082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G035082P06U = N3.frac (6750257991573939167649) (5244950450726883005000) := rfl
  have hBridge2 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (506861846790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6750257991573939167649 : Int) * 1048990090145376601 * (844769744650000000000 : Int) = (2250085997191313055883 : Int) * 5244950450726883005000 * (506861846790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G035082P06U / q11EdgeS003G035082Y) = N3.frac (2250085997191313055883) (844769744650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G035082P06AtanArgument = N3.frac (2250085997191313055883) (844769744650000000000) := rfl
  have hInt10 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2250085997191313055883 : Int) * 844769744650000000000 = (2250085997191313055883 : Int) * 844769744650000000000 := rfl
  have hBridge13 : (q11EdgeS003G035082P06U / q11EdgeS003G035082Y) = q11EdgeS003G035082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G035082P06LogK : Int := 1
def q11EdgeS003G035082P06LogDown : Rat := ((1038953382685 : Rat) / 1099511627776)
def q11EdgeS003G035082P06LogUp : Rat := ((519476691343 : Rat) / 549755813888)
def q11EdgeS003G035082P06LogY : Rat := ((-60558245091 : Rat) / 2138465010461)
theorem q11EdgeS003G035082P06LogK_exact : logRed q11EdgeS003G035082P06LogArgument = q11EdgeS003G035082P06LogK := by
  have hBridge1 : q11EdgeS003G035082P06LogArgument = N3.frac (51988706246092066819473008034479626928187201) (27509505230580133188872563402957830025000000) := rfl
  have hInt2 : (27509505230580133188872563402957830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10790285607771697620534023403636701592652801 : Int) * 51988706246092066819473008034479626928187201 + (-20391969396464777177325867911363121626137661 : Int) * 27509505230580133188872563402957830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G035082P06LogArgument.num = (51988706246092066819473008034479626928187201 : Int) ∧ q11EdgeS003G035082P06LogArgument.den = (27509505230580133188872563402957830025000000 : Nat) := N3.canonical hInt2 (10790285607771697620534023403636701592652801) (-20391969396464777177325867911363121626137661) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 51988706246092066819473008034479626928187201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (51988706246092066819473008034479626928187201 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 51988706246092066819473008034479626928187201 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27509505230580133188872563402957830025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27509505230580133188872563402957830025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27509505230580133188872563402957830025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (55019010461160266377745126805915660050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51988706246092066819473008034479626928187201 : Int) * 1 * (55019010461160266377745126805915660050000000 : Int) = (51988706246092066819473008034479626928187201 : Int) * 27509505230580133188872563402957830025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G035082P06LogArgument / pow2z (1 : Int)) = N3.frac (51988706246092066819473008034479626928187201) (55019010461160266377745126805915660050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (55019010461160266377745126805915660050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55019010461160266377745126805915660049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (51988706246092066819473008034479626928187201 : Int) * 3 ≤ (4 : Int) * 55019010461160266377745126805915660050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64109923106364865052561483120223759415438397 rfl
  have hBridge42 : (q11EdgeS003G035082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (55019010461160266377745126805915660050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55019010461160266377745126805915660049999999 rfl
  have hInt45 : (2 : Int) * 55019010461160266377745126805915660050000000 ≤ (51988706246092066819473008034479626928187201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45928097815955667702928770491607560684561603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G035082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G035082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G035082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 51988706246092066819473008034479626928187201 : Int) - (Nat.log2 27509505230580133188872563402957830025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G035082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G035082P06LogDown_exact : rdn (q11EdgeS003G035082P06LogArgument / pow2z q11EdgeS003G035082P06LogK) = q11EdgeS003G035082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G035082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G035082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P06LogArgument = N3.frac (51988706246092066819473008034479626928187201) (27509505230580133188872563402957830025000000) := rfl
  have hInt10 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55019010461160266377745126805915660050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51988706246092066819473008034479626928187201 : Int) * 1 * (55019010461160266377745126805915660050000000 : Int) = (51988706246092066819473008034479626928187201 : Int) * 27509505230580133188872563402957830025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P06LogArgument / pow2z q11EdgeS003G035082P06LogK) = N3.frac (51988706246092066819473008034479626928187201) (55019010461160266377745126805915660050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (55019010461160266377745126805915660050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1038953382685 : Int) * 55019010461160266377745126805915660050000000 ≤ (51988706246092066819473008034479626928187201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5126264364954700705476459158295794109294976 rfl
  have hInt18 : (51988706246092066819473008034479626928187201 : Int) * 1099511627776 < ((1038953382685 : Int)+1) * 55019010461160266377745126805915660050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49892746096205565672268667647619865940705023 rfl
  have hBridge19 : (rdn (q11EdgeS003G035082P06LogArgument / pow2z q11EdgeS003G035082P06LogK)) = N3.frac (1038953382685) 1099511627776 := root129_rdn_cert (1038953382685 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082P06LogDown = N3.frac (1038953382685) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1038953382685 : Int) * 1099511627776 = (1038953382685 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G035082P06LogArgument / pow2z q11EdgeS003G035082P06LogK)) = q11EdgeS003G035082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082P06LogUp_exact : rup (q11EdgeS003G035082P06LogArgument / pow2z q11EdgeS003G035082P06LogK) = q11EdgeS003G035082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G035082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G035082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P06LogArgument = N3.frac (51988706246092066819473008034479626928187201) (27509505230580133188872563402957830025000000) := rfl
  have hInt10 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55019010461160266377745126805915660050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51988706246092066819473008034479626928187201 : Int) * 1 * (55019010461160266377745126805915660050000000 : Int) = (51988706246092066819473008034479626928187201 : Int) * 27509505230580133188872563402957830025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P06LogArgument / pow2z q11EdgeS003G035082P06LogK) = N3.frac (51988706246092066819473008034479626928187201) (55019010461160266377745126805915660050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (55019010461160266377745126805915660050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1038953382686 : Int)-1) * 55019010461160266377745126805915660050000000 < (51988706246092066819473008034479626928187201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5126264364954700705476459158295794109294975 rfl
  have hInt18 : (51988706246092066819473008034479626928187201 : Int) * 1099511627776 ≤ (1038953382686 : Int) * 55019010461160266377745126805915660050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49892746096205565672268667647619865940705024 rfl
  have hBridge19 : (rup (q11EdgeS003G035082P06LogArgument / pow2z q11EdgeS003G035082P06LogK)) = N3.frac (1038953382686) 1099511627776 := root129_rup_cert (1038953382686 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082P06LogUp = N3.frac (519476691343) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1038953382686 : Int) * 549755813888 = (519476691343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G035082P06LogArgument / pow2z q11EdgeS003G035082P06LogK)) = q11EdgeS003G035082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082P06LogY_exact : logCoordinate q11EdgeS003G035082P06LogDown = q11EdgeS003G035082P06LogY := by
  have hBridge1 : q11EdgeS003G035082P06LogDown = N3.frac (1038953382685) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1038953382685 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-60558245091 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G035082P06LogDown - (1 : Rat)) = N3.frac (-60558245091) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1038953382685 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2138465010461 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G035082P06LogDown + (1 : Rat)) = N3.frac (2138465010461) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-60558245091 : Int) * 1099511627776 * (2138465010461 : Int) = (-60558245091 : Int) * 1099511627776 * (2138465010461 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G035082P06LogDown - (1 : Rat)) / (q11EdgeS003G035082P06LogDown + (1 : Rat))) = N3.frac (-60558245091) (2138465010461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G035082P06LogDown = ((q11EdgeS003G035082P06LogDown - (1 : Rat)) / (q11EdgeS003G035082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G035082P06LogDown = N3.frac (-60558245091) (2138465010461) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G035082P06LogY = N3.frac (-60558245091) (2138465010461) := rfl
  have hInt23 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-60558245091 : Int) * 2138465010461 = (-60558245091 : Int) * 2138465010461 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G035082P06LogDown = q11EdgeS003G035082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G035082P06LogH0 : Rat := ((770190841408196665394345375089611874604164619796517851830299568900232357523796433416231384467274549287326052744353751818089452 : Rat) / 769984914896039789955610663805048386973184367542269619613127366176580099567540204655071324042873737540829712556109649297441385)
def q11EdgeS003G035082P06LogH1 : Rat := ((168456182980406462292826158061912484799263537613507305733751700924258643000244266016635607940060416321 : Rat) / 505125361275619603361002486674815803529327749178273546894865858184161249429677405855835181930384275555)
def q11EdgeS003G035082P06LogH2 : Rat := ((7368048430152570888043304610742293138408075673226929518759061141428955725152 : Rat) / 36819138439914148283682050191470922214631783690248422860822572900341613352985)
def q11EdgeS003G035082P06LogH3 : Rat := ((230182475554644140947823944534464523666677966368231 : Rat) / 1610272292051310380053365122578960397963289055988957)
def q11EdgeS003G035082P06LogH4 : Rat := ((50336364320062127864142260 : Rat) / 452730227495630519103819579)
def q11EdgeS003G035082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082P06LogP1 : Rat := ((3667301048501625598281 : Rat) / 4573032600965964839432521)
def q11EdgeS003G035082P06LogP2 : Rat := ((13449096980341122468810704837826771190154961 : Rat) / 20912627169497537403290456137389096077445312415441)
def q11EdgeS003G035082P06LogP3 : Rat := ((49321887457405045146468651219265049604923650935799104728725222041 : Rat) / 95634125817958826710862468029794603154887749844801098339798890650237956761)
def q11EdgeS003G035082P06LogP4 : Rat := ((180878209586620698730300753790902346648183441658025206573112793925362964680771192911521 : Rat) / 437337975130406582996538949502005024700716665955215192116766976782823592579807277797259897775224481)
def q11EdgeS003G035082P06LogP5 : Rat := ((663334847668110875332008941426171521411969091300964571619537590636907953175484840830702856394719787922695401 : Rat) / 1999960817911791662222365360532593212917361993616284726267863288770337920954649882220964478033438279326830422223661426746601)
def q11EdgeS003G035082P06LogP6 : Rat := ((2432648582360929109107425854401031024854413463091238054209327529289162941171798700538129492896896757287975527378151766704752205681 : Rat) / 9145886020965179026096562444950497704431960548079391991617518982118373944242989508295419389179066177605884596610447731071019465320990992720105611121)
theorem q11EdgeS003G035082P06LogH6_exact : hsum (q11EdgeS003G035082P06LogY ^ 2) 6 0 = q11EdgeS003G035082P06LogH6 := by
  have hBridge1 : q11EdgeS003G035082P06LogY = N3.frac (-60558245091) (2138465010461) := rfl
  have hInt2 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60558245091 : Int) * (-60558245091 : Int) * (4573032600965964839432521 : Int) = (3667301048501625598281 : Int) * 2138465010461 * 2138465010461 := rfl
  have hBridge6 : (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) = N3.frac (3667301048501625598281) (4573032600965964839432521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P06LogY ^ 2) = (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) := pow_two q11EdgeS003G035082P06LogY
  have hBridge8 : (q11EdgeS003G035082P06LogY ^ 2) = N3.frac (3667301048501625598281) (4573032600965964839432521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G035082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G035082P06LogH5_exact : hsum (q11EdgeS003G035082P06LogY ^ 2) 5 1 = q11EdgeS003G035082P06LogH5 := by
  have hBridge1 : q11EdgeS003G035082P06LogY = N3.frac (-60558245091) (2138465010461) := rfl
  have hInt2 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60558245091 : Int) * (-60558245091 : Int) * (4573032600965964839432521 : Int) = (3667301048501625598281 : Int) * 2138465010461 * 2138465010461 := rfl
  have hBridge6 : (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) = N3.frac (3667301048501625598281) (4573032600965964839432521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P06LogY ^ 2) = (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) := pow_two q11EdgeS003G035082P06LogY
  have hBridge8 : (q11EdgeS003G035082P06LogY ^ 2) = N3.frac (3667301048501625598281) (4573032600965964839432521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3667301048501625598281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4573032600965964839432521 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G035082P06LogY ^ 2) * q11EdgeS003G035082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082P06LogY ^ 2) * q11EdgeS003G035082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082P06LogY ^ 2) * q11EdgeS003G035082P06LogH6)) = q11EdgeS003G035082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P06LogY ^ 2) 5 0 q11EdgeS003G035082P06LogH6 q11EdgeS003G035082P06LogH5 q11EdgeS003G035082P06LogH6_exact hBridge32
theorem q11EdgeS003G035082P06LogH4_exact : hsum (q11EdgeS003G035082P06LogY ^ 2) 4 2 = q11EdgeS003G035082P06LogH4 := by
  have hBridge1 : q11EdgeS003G035082P06LogY = N3.frac (-60558245091) (2138465010461) := rfl
  have hInt2 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60558245091 : Int) * (-60558245091 : Int) * (4573032600965964839432521 : Int) = (3667301048501625598281 : Int) * 2138465010461 * 2138465010461 := rfl
  have hBridge6 : (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) = N3.frac (3667301048501625598281) (4573032600965964839432521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P06LogY ^ 2) = (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) := pow_two q11EdgeS003G035082P06LogY
  have hBridge8 : (q11EdgeS003G035082P06LogY ^ 2) = N3.frac (3667301048501625598281) (4573032600965964839432521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P06LogH4 = N3.frac (50336364320062127864142260) (452730227495630519103819579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50303358610625613233757731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3667301048501625598281 : Int) * (1 : Int) * (50303358610625613233757731 : Int) = (3667301048501625598281 : Int) * 4573032600965964839432521 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G035082P06LogY ^ 2) * q11EdgeS003G035082P06LogH5) = N3.frac (3667301048501625598281) (50303358610625613233757731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50303358610625613233757731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (452730227495630519103819579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50303358610625613233757731 + (3667301048501625598281 : Int) * 9) * (452730227495630519103819579 : Int) = (50336364320062127864142260 : Int) * 9 * 50303358610625613233757731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082P06LogY ^ 2) * q11EdgeS003G035082P06LogH5)) = N3.frac (50336364320062127864142260) (452730227495630519103819579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (452730227495630519103819579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (452730227495630519103819579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50336364320062127864142260 : Int) * 452730227495630519103819579 = (50336364320062127864142260 : Int) * 452730227495630519103819579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082P06LogY ^ 2) * q11EdgeS003G035082P06LogH5)) = q11EdgeS003G035082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P06LogY ^ 2) 4 1 q11EdgeS003G035082P06LogH5 q11EdgeS003G035082P06LogH4 q11EdgeS003G035082P06LogH5_exact hBridge32
theorem q11EdgeS003G035082P06LogH3_exact : hsum (q11EdgeS003G035082P06LogY ^ 2) 3 3 = q11EdgeS003G035082P06LogH3 := by
  have hBridge1 : q11EdgeS003G035082P06LogY = N3.frac (-60558245091) (2138465010461) := rfl
  have hInt2 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60558245091 : Int) * (-60558245091 : Int) * (4573032600965964839432521 : Int) = (3667301048501625598281 : Int) * 2138465010461 * 2138465010461 := rfl
  have hBridge6 : (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) = N3.frac (3667301048501625598281) (4573032600965964839432521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P06LogY ^ 2) = (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) := pow_two q11EdgeS003G035082P06LogY
  have hBridge8 : (q11EdgeS003G035082P06LogY ^ 2) = N3.frac (3667301048501625598281) (4573032600965964839432521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P06LogH3 = N3.frac (230182475554644140947823944534464523666677966368231) (1610272292051310380053365122578960397963289055988957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P06LogH4 = N3.frac (50336364320062127864142260) (452730227495630519103819579) := rfl
  have hInt19 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (452730227495630519103819579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (230038898864472911436195017511280056851898436569851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3667301048501625598281 : Int) * (50336364320062127864142260 : Int) * (230038898864472911436195017511280056851898436569851 : Int) = (20510955738747073089846717597780973539932828340 : Int) * 4573032600965964839432521 * 452730227495630519103819579 := rfl
  have hBridge23 : ((q11EdgeS003G035082P06LogY ^ 2) * q11EdgeS003G035082P06LogH4) = N3.frac (20510955738747073089846717597780973539932828340) (230038898864472911436195017511280056851898436569851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (230038898864472911436195017511280056851898436569851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1610272292051310380053365122578960397963289055988957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 230038898864472911436195017511280056851898436569851 + (20510955738747073089846717597780973539932828340 : Int) * 7) * (1610272292051310380053365122578960397963289055988957 : Int) = (230182475554644140947823944534464523666677966368231 : Int) * 7 * 230038898864472911436195017511280056851898436569851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082P06LogY ^ 2) * q11EdgeS003G035082P06LogH4)) = N3.frac (230182475554644140947823944534464523666677966368231) (1610272292051310380053365122578960397963289055988957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1610272292051310380053365122578960397963289055988957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1610272292051310380053365122578960397963289055988957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (230182475554644140947823944534464523666677966368231 : Int) * 1610272292051310380053365122578960397963289055988957 = (230182475554644140947823944534464523666677966368231 : Int) * 1610272292051310380053365122578960397963289055988957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082P06LogY ^ 2) * q11EdgeS003G035082P06LogH4)) = q11EdgeS003G035082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P06LogY ^ 2) 3 2 q11EdgeS003G035082P06LogH4 q11EdgeS003G035082P06LogH3 q11EdgeS003G035082P06LogH4_exact hBridge32
theorem q11EdgeS003G035082P06LogH2_exact : hsum (q11EdgeS003G035082P06LogY ^ 2) 2 4 = q11EdgeS003G035082P06LogH2 := by
  have hBridge1 : q11EdgeS003G035082P06LogY = N3.frac (-60558245091) (2138465010461) := rfl
  have hInt2 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60558245091 : Int) * (-60558245091 : Int) * (4573032600965964839432521 : Int) = (3667301048501625598281 : Int) * 2138465010461 * 2138465010461 := rfl
  have hBridge6 : (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) = N3.frac (3667301048501625598281) (4573032600965964839432521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P06LogY ^ 2) = (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) := pow_two q11EdgeS003G035082P06LogY
  have hBridge8 : (q11EdgeS003G035082P06LogY ^ 2) = N3.frac (3667301048501625598281) (4573032600965964839432521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P06LogH2 = N3.frac (7368048430152570888043304610742293138408075673226929518759061141428955725152) (36819138439914148283682050191470922214631783690248422860822572900341613352985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P06LogH3 = N3.frac (230182475554644140947823944534464523666677966368231) (1610272292051310380053365122578960397963289055988957) := rfl
  have hInt19 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1610272292051310380053365122578960397963289055988957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7363827687982829656736410038294184442926356738049684572164514580068322670597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3667301048501625598281 : Int) * (230182475554644140947823944534464523666677966368231 : Int) * (7363827687982829656736410038294184442926356738049684572164514580068322670597 : Int) = (844148433948246261378914489621739096343787035448989318909312272126610911 : Int) * 4573032600965964839432521 * 1610272292051310380053365122578960397963289055988957 := rfl
  have hBridge23 : ((q11EdgeS003G035082P06LogY ^ 2) * q11EdgeS003G035082P06LogH3) = N3.frac (844148433948246261378914489621739096343787035448989318909312272126610911) (7363827687982829656736410038294184442926356738049684572164514580068322670597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7363827687982829656736410038294184442926356738049684572164514580068322670597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36819138439914148283682050191470922214631783690248422860822572900341613352985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7363827687982829656736410038294184442926356738049684572164514580068322670597 + (844148433948246261378914489621739096343787035448989318909312272126610911 : Int) * 5) * (36819138439914148283682050191470922214631783690248422860822572900341613352985 : Int) = (7368048430152570888043304610742293138408075673226929518759061141428955725152 : Int) * 5 * 7363827687982829656736410038294184442926356738049684572164514580068322670597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082P06LogY ^ 2) * q11EdgeS003G035082P06LogH3)) = N3.frac (7368048430152570888043304610742293138408075673226929518759061141428955725152) (36819138439914148283682050191470922214631783690248422860822572900341613352985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36819138439914148283682050191470922214631783690248422860822572900341613352985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36819138439914148283682050191470922214631783690248422860822572900341613352985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7368048430152570888043304610742293138408075673226929518759061141428955725152 : Int) * 36819138439914148283682050191470922214631783690248422860822572900341613352985 = (7368048430152570888043304610742293138408075673226929518759061141428955725152 : Int) * 36819138439914148283682050191470922214631783690248422860822572900341613352985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082P06LogY ^ 2) * q11EdgeS003G035082P06LogH3)) = q11EdgeS003G035082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P06LogY ^ 2) 2 3 q11EdgeS003G035082P06LogH3 q11EdgeS003G035082P06LogH2 q11EdgeS003G035082P06LogH3_exact hBridge32
theorem q11EdgeS003G035082P06LogH1_exact : hsum (q11EdgeS003G035082P06LogY ^ 2) 1 5 = q11EdgeS003G035082P06LogH1 := by
  have hBridge1 : q11EdgeS003G035082P06LogY = N3.frac (-60558245091) (2138465010461) := rfl
  have hInt2 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60558245091 : Int) * (-60558245091 : Int) * (4573032600965964839432521 : Int) = (3667301048501625598281 : Int) * 2138465010461 * 2138465010461 := rfl
  have hBridge6 : (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) = N3.frac (3667301048501625598281) (4573032600965964839432521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P06LogY ^ 2) = (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) := pow_two q11EdgeS003G035082P06LogY
  have hBridge8 : (q11EdgeS003G035082P06LogY ^ 2) = N3.frac (3667301048501625598281) (4573032600965964839432521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P06LogH1 = N3.frac (168456182980406462292826158061912484799263537613507305733751700924258643000244266016635607940060416321) (505125361275619603361002486674815803529327749178273546894865858184161249429677405855835181930384275555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P06LogH2 = N3.frac (7368048430152570888043304610742293138408075673226929518759061141428955725152) (36819138439914148283682050191470922214631783690248422860822572900341613352985) := rfl
  have hInt19 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36819138439914148283682050191470922214631783690248422860822572900341613352985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (168375120425206534453667495558271934509775916392757848964955286061387083143225801951945060643461425185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3667301048501625598281 : Int) * (7368048430152570888043304610742293138408075673226929518759061141428955725152 : Int) * (168375120425206534453667495558271934509775916392757848964955286061387083143225801951945060643461425185 : Int) = (27020851733309279719554167880183429829207073583152256265471620957186619006154688230182432199663712 : Int) * 4573032600965964839432521 * 36819138439914148283682050191470922214631783690248422860822572900341613352985 := rfl
  have hBridge23 : ((q11EdgeS003G035082P06LogY ^ 2) * q11EdgeS003G035082P06LogH2) = N3.frac (27020851733309279719554167880183429829207073583152256265471620957186619006154688230182432199663712) (168375120425206534453667495558271934509775916392757848964955286061387083143225801951945060643461425185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (168375120425206534453667495558271934509775916392757848964955286061387083143225801951945060643461425185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (505125361275619603361002486674815803529327749178273546894865858184161249429677405855835181930384275555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 168375120425206534453667495558271934509775916392757848964955286061387083143225801951945060643461425185 + (27020851733309279719554167880183429829207073583152256265471620957186619006154688230182432199663712 : Int) * 3) * (505125361275619603361002486674815803529327749178273546894865858184161249429677405855835181930384275555 : Int) = (168456182980406462292826158061912484799263537613507305733751700924258643000244266016635607940060416321 : Int) * 3 * 168375120425206534453667495558271934509775916392757848964955286061387083143225801951945060643461425185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082P06LogY ^ 2) * q11EdgeS003G035082P06LogH2)) = N3.frac (168456182980406462292826158061912484799263537613507305733751700924258643000244266016635607940060416321) (505125361275619603361002486674815803529327749178273546894865858184161249429677405855835181930384275555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505125361275619603361002486674815803529327749178273546894865858184161249429677405855835181930384275555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (505125361275619603361002486674815803529327749178273546894865858184161249429677405855835181930384275555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168456182980406462292826158061912484799263537613507305733751700924258643000244266016635607940060416321 : Int) * 505125361275619603361002486674815803529327749178273546894865858184161249429677405855835181930384275555 = (168456182980406462292826158061912484799263537613507305733751700924258643000244266016635607940060416321 : Int) * 505125361275619603361002486674815803529327749178273546894865858184161249429677405855835181930384275555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082P06LogY ^ 2) * q11EdgeS003G035082P06LogH2)) = q11EdgeS003G035082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P06LogY ^ 2) 1 4 q11EdgeS003G035082P06LogH2 q11EdgeS003G035082P06LogH1 q11EdgeS003G035082P06LogH2_exact hBridge32
theorem q11EdgeS003G035082P06LogH0_exact : hsum (q11EdgeS003G035082P06LogY ^ 2) 0 6 = q11EdgeS003G035082P06LogH0 := by
  have hBridge1 : q11EdgeS003G035082P06LogY = N3.frac (-60558245091) (2138465010461) := rfl
  have hInt2 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60558245091 : Int) * (-60558245091 : Int) * (4573032600965964839432521 : Int) = (3667301048501625598281 : Int) * 2138465010461 * 2138465010461 := rfl
  have hBridge6 : (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) = N3.frac (3667301048501625598281) (4573032600965964839432521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P06LogY ^ 2) = (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) := pow_two q11EdgeS003G035082P06LogY
  have hBridge8 : (q11EdgeS003G035082P06LogY ^ 2) = N3.frac (3667301048501625598281) (4573032600965964839432521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P06LogH0 = N3.frac (770190841408196665394345375089611874604164619796517851830299568900232357523796433416231384467274549287326052744353751818089452) (769984914896039789955610663805048386973184367542269619613127366176580099567540204655071324042873737540829712556109649297441385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P06LogH1 = N3.frac (168456182980406462292826158061912484799263537613507305733751700924258643000244266016635607940060416321) (505125361275619603361002486674815803529327749178273546894865858184161249429677405855835181930384275555) := rfl
  have hInt19 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505125361275619603361002486674815803529327749178273546894865858184161249429677405855835181930384275555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (769984914896039789955610663805048386973184367542269619613127366176580099567540204655071324042873737540829712556109649297441385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3667301048501625598281 : Int) * (168456182980406462292826158061912484799263537613507305733751700924258643000244266016635607940060416321 : Int) * (769984914896039789955610663805048386973184367542269619613127366176580099567540204655071324042873737540829712556109649297441385 : Int) = (205926512156875438734711284563487630980252254248232217172202723652257956256228761160060424400811746496340188244102520648067 : Int) * 4573032600965964839432521 * 505125361275619603361002486674815803529327749178273546894865858184161249429677405855835181930384275555 := rfl
  have hBridge23 : ((q11EdgeS003G035082P06LogY ^ 2) * q11EdgeS003G035082P06LogH1) = N3.frac (205926512156875438734711284563487630980252254248232217172202723652257956256228761160060424400811746496340188244102520648067) (769984914896039789955610663805048386973184367542269619613127366176580099567540204655071324042873737540829712556109649297441385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (769984914896039789955610663805048386973184367542269619613127366176580099567540204655071324042873737540829712556109649297441385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (769984914896039789955610663805048386973184367542269619613127366176580099567540204655071324042873737540829712556109649297441385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 769984914896039789955610663805048386973184367542269619613127366176580099567540204655071324042873737540829712556109649297441385 + (205926512156875438734711284563487630980252254248232217172202723652257956256228761160060424400811746496340188244102520648067 : Int) * 1) * (769984914896039789955610663805048386973184367542269619613127366176580099567540204655071324042873737540829712556109649297441385 : Int) = (770190841408196665394345375089611874604164619796517851830299568900232357523796433416231384467274549287326052744353751818089452 : Int) * 1 * 769984914896039789955610663805048386973184367542269619613127366176580099567540204655071324042873737540829712556109649297441385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082P06LogY ^ 2) * q11EdgeS003G035082P06LogH1)) = N3.frac (770190841408196665394345375089611874604164619796517851830299568900232357523796433416231384467274549287326052744353751818089452) (769984914896039789955610663805048386973184367542269619613127366176580099567540204655071324042873737540829712556109649297441385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (769984914896039789955610663805048386973184367542269619613127366176580099567540204655071324042873737540829712556109649297441385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (769984914896039789955610663805048386973184367542269619613127366176580099567540204655071324042873737540829712556109649297441385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (770190841408196665394345375089611874604164619796517851830299568900232357523796433416231384467274549287326052744353751818089452 : Int) * 769984914896039789955610663805048386973184367542269619613127366176580099567540204655071324042873737540829712556109649297441385 = (770190841408196665394345375089611874604164619796517851830299568900232357523796433416231384467274549287326052744353751818089452 : Int) * 769984914896039789955610663805048386973184367542269619613127366176580099567540204655071324042873737540829712556109649297441385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082P06LogY ^ 2) * q11EdgeS003G035082P06LogH1)) = q11EdgeS003G035082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P06LogY ^ 2) 0 5 q11EdgeS003G035082P06LogH1 q11EdgeS003G035082P06LogH0 q11EdgeS003G035082P06LogH1_exact hBridge32
theorem q11EdgeS003G035082P06LogP0_exact : (q11EdgeS003G035082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G035082P06LogP0 := by
  have hBridge1 : q11EdgeS003G035082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G035082P06LogP1_exact : (q11EdgeS003G035082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G035082P06LogP1 := by
  have hBridge1 : q11EdgeS003G035082P06LogP1 = N3.frac (3667301048501625598281) (4573032600965964839432521) := rfl
  have hBridge2 : q11EdgeS003G035082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082P06LogY = N3.frac (-60558245091) (2138465010461) := rfl
  have hInt4 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60558245091 : Int) * (-60558245091 : Int) * (4573032600965964839432521 : Int) = (3667301048501625598281 : Int) * 2138465010461 * 2138465010461 := rfl
  have hBridge8 : (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) = N3.frac (3667301048501625598281) (4573032600965964839432521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P06LogY ^ 2) = (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) := pow_two q11EdgeS003G035082P06LogY
  have hBridge10 : (q11EdgeS003G035082P06LogY ^ 2) = N3.frac (3667301048501625598281) (4573032600965964839432521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3667301048501625598281 : Int) * (4573032600965964839432521 : Int) = (3667301048501625598281 : Int) * 1 * 4573032600965964839432521 := rfl
  have hBridge15 : (q11EdgeS003G035082P06LogP0 * (q11EdgeS003G035082P06LogY ^ 2)) = N3.frac (3667301048501625598281) (4573032600965964839432521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3667301048501625598281 : Int) * 4573032600965964839432521 = (3667301048501625598281 : Int) * 4573032600965964839432521 := rfl
  have hBridge19 : (q11EdgeS003G035082P06LogP0 * (q11EdgeS003G035082P06LogY ^ 2)) = q11EdgeS003G035082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P06LogY ^ 2) 0 q11EdgeS003G035082P06LogP0 q11EdgeS003G035082P06LogP1 q11EdgeS003G035082P06LogP0_exact hBridge19
theorem q11EdgeS003G035082P06LogP2_exact : (q11EdgeS003G035082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G035082P06LogP2 := by
  have hBridge1 : q11EdgeS003G035082P06LogP2 = N3.frac (13449096980341122468810704837826771190154961) (20912627169497537403290456137389096077445312415441) := rfl
  have hBridge2 : q11EdgeS003G035082P06LogP1 = N3.frac (3667301048501625598281) (4573032600965964839432521) := rfl
  have hBridge3 : q11EdgeS003G035082P06LogY = N3.frac (-60558245091) (2138465010461) := rfl
  have hInt4 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60558245091 : Int) * (-60558245091 : Int) * (4573032600965964839432521 : Int) = (3667301048501625598281 : Int) * 2138465010461 * 2138465010461 := rfl
  have hBridge8 : (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) = N3.frac (3667301048501625598281) (4573032600965964839432521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P06LogY ^ 2) = (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) := pow_two q11EdgeS003G035082P06LogY
  have hBridge10 : (q11EdgeS003G035082P06LogY ^ 2) = N3.frac (3667301048501625598281) (4573032600965964839432521) := hBridge9.trans hBridge8
  have hInt11 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20912627169497537403290456137389096077445312415441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3667301048501625598281 : Int) * (3667301048501625598281 : Int) * (20912627169497537403290456137389096077445312415441 : Int) = (13449096980341122468810704837826771190154961 : Int) * 4573032600965964839432521 * 4573032600965964839432521 := rfl
  have hBridge15 : (q11EdgeS003G035082P06LogP1 * (q11EdgeS003G035082P06LogY ^ 2)) = N3.frac (13449096980341122468810704837826771190154961) (20912627169497537403290456137389096077445312415441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20912627169497537403290456137389096077445312415441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20912627169497537403290456137389096077445312415441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13449096980341122468810704837826771190154961 : Int) * 20912627169497537403290456137389096077445312415441 = (13449096980341122468810704837826771190154961 : Int) * 20912627169497537403290456137389096077445312415441 := rfl
  have hBridge19 : (q11EdgeS003G035082P06LogP1 * (q11EdgeS003G035082P06LogY ^ 2)) = q11EdgeS003G035082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P06LogY ^ 2) 1 q11EdgeS003G035082P06LogP1 q11EdgeS003G035082P06LogP2 q11EdgeS003G035082P06LogP1_exact hBridge19
theorem q11EdgeS003G035082P06LogP3_exact : (q11EdgeS003G035082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G035082P06LogP3 := by
  have hBridge1 : q11EdgeS003G035082P06LogP3 = N3.frac (49321887457405045146468651219265049604923650935799104728725222041) (95634125817958826710862468029794603154887749844801098339798890650237956761) := rfl
  have hBridge2 : q11EdgeS003G035082P06LogP2 = N3.frac (13449096980341122468810704837826771190154961) (20912627169497537403290456137389096077445312415441) := rfl
  have hBridge3 : q11EdgeS003G035082P06LogY = N3.frac (-60558245091) (2138465010461) := rfl
  have hInt4 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60558245091 : Int) * (-60558245091 : Int) * (4573032600965964839432521 : Int) = (3667301048501625598281 : Int) * 2138465010461 * 2138465010461 := rfl
  have hBridge8 : (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) = N3.frac (3667301048501625598281) (4573032600965964839432521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P06LogY ^ 2) = (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) := pow_two q11EdgeS003G035082P06LogY
  have hBridge10 : (q11EdgeS003G035082P06LogY ^ 2) = N3.frac (3667301048501625598281) (4573032600965964839432521) := hBridge9.trans hBridge8
  have hInt11 : (20912627169497537403290456137389096077445312415441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (95634125817958826710862468029794603154887749844801098339798890650237956761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13449096980341122468810704837826771190154961 : Int) * (3667301048501625598281 : Int) * (95634125817958826710862468029794603154887749844801098339798890650237956761 : Int) = (49321887457405045146468651219265049604923650935799104728725222041 : Int) * 20912627169497537403290456137389096077445312415441 * 4573032600965964839432521 := rfl
  have hBridge15 : (q11EdgeS003G035082P06LogP2 * (q11EdgeS003G035082P06LogY ^ 2)) = N3.frac (49321887457405045146468651219265049604923650935799104728725222041) (95634125817958826710862468029794603154887749844801098339798890650237956761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (95634125817958826710862468029794603154887749844801098339798890650237956761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (95634125817958826710862468029794603154887749844801098339798890650237956761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49321887457405045146468651219265049604923650935799104728725222041 : Int) * 95634125817958826710862468029794603154887749844801098339798890650237956761 = (49321887457405045146468651219265049604923650935799104728725222041 : Int) * 95634125817958826710862468029794603154887749844801098339798890650237956761 := rfl
  have hBridge19 : (q11EdgeS003G035082P06LogP2 * (q11EdgeS003G035082P06LogY ^ 2)) = q11EdgeS003G035082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P06LogY ^ 2) 2 q11EdgeS003G035082P06LogP2 q11EdgeS003G035082P06LogP3 q11EdgeS003G035082P06LogP2_exact hBridge19
theorem q11EdgeS003G035082P06LogP4_exact : (q11EdgeS003G035082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G035082P06LogP4 := by
  have hBridge1 : q11EdgeS003G035082P06LogP4 = N3.frac (180878209586620698730300753790902346648183441658025206573112793925362964680771192911521) (437337975130406582996538949502005024700716665955215192116766976782823592579807277797259897775224481) := rfl
  have hBridge2 : q11EdgeS003G035082P06LogP3 = N3.frac (49321887457405045146468651219265049604923650935799104728725222041) (95634125817958826710862468029794603154887749844801098339798890650237956761) := rfl
  have hBridge3 : q11EdgeS003G035082P06LogY = N3.frac (-60558245091) (2138465010461) := rfl
  have hInt4 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60558245091 : Int) * (-60558245091 : Int) * (4573032600965964839432521 : Int) = (3667301048501625598281 : Int) * 2138465010461 * 2138465010461 := rfl
  have hBridge8 : (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) = N3.frac (3667301048501625598281) (4573032600965964839432521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P06LogY ^ 2) = (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) := pow_two q11EdgeS003G035082P06LogY
  have hBridge10 : (q11EdgeS003G035082P06LogY ^ 2) = N3.frac (3667301048501625598281) (4573032600965964839432521) := hBridge9.trans hBridge8
  have hInt11 : (95634125817958826710862468029794603154887749844801098339798890650237956761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (437337975130406582996538949502005024700716665955215192116766976782823592579807277797259897775224481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49321887457405045146468651219265049604923650935799104728725222041 : Int) * (3667301048501625598281 : Int) * (437337975130406582996538949502005024700716665955215192116766976782823592579807277797259897775224481 : Int) = (180878209586620698730300753790902346648183441658025206573112793925362964680771192911521 : Int) * 95634125817958826710862468029794603154887749844801098339798890650237956761 * 4573032600965964839432521 := rfl
  have hBridge15 : (q11EdgeS003G035082P06LogP3 * (q11EdgeS003G035082P06LogY ^ 2)) = N3.frac (180878209586620698730300753790902346648183441658025206573112793925362964680771192911521) (437337975130406582996538949502005024700716665955215192116766976782823592579807277797259897775224481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (437337975130406582996538949502005024700716665955215192116766976782823592579807277797259897775224481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (437337975130406582996538949502005024700716665955215192116766976782823592579807277797259897775224481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (180878209586620698730300753790902346648183441658025206573112793925362964680771192911521 : Int) * 437337975130406582996538949502005024700716665955215192116766976782823592579807277797259897775224481 = (180878209586620698730300753790902346648183441658025206573112793925362964680771192911521 : Int) * 437337975130406582996538949502005024700716665955215192116766976782823592579807277797259897775224481 := rfl
  have hBridge19 : (q11EdgeS003G035082P06LogP3 * (q11EdgeS003G035082P06LogY ^ 2)) = q11EdgeS003G035082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P06LogY ^ 2) 3 q11EdgeS003G035082P06LogP3 q11EdgeS003G035082P06LogP4 q11EdgeS003G035082P06LogP3_exact hBridge19
theorem q11EdgeS003G035082P06LogP5_exact : (q11EdgeS003G035082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G035082P06LogP5 := by
  have hBridge1 : q11EdgeS003G035082P06LogP5 = N3.frac (663334847668110875332008941426171521411969091300964571619537590636907953175484840830702856394719787922695401) (1999960817911791662222365360532593212917361993616284726267863288770337920954649882220964478033438279326830422223661426746601) := rfl
  have hBridge2 : q11EdgeS003G035082P06LogP4 = N3.frac (180878209586620698730300753790902346648183441658025206573112793925362964680771192911521) (437337975130406582996538949502005024700716665955215192116766976782823592579807277797259897775224481) := rfl
  have hBridge3 : q11EdgeS003G035082P06LogY = N3.frac (-60558245091) (2138465010461) := rfl
  have hInt4 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60558245091 : Int) * (-60558245091 : Int) * (4573032600965964839432521 : Int) = (3667301048501625598281 : Int) * 2138465010461 * 2138465010461 := rfl
  have hBridge8 : (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) = N3.frac (3667301048501625598281) (4573032600965964839432521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P06LogY ^ 2) = (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) := pow_two q11EdgeS003G035082P06LogY
  have hBridge10 : (q11EdgeS003G035082P06LogY ^ 2) = N3.frac (3667301048501625598281) (4573032600965964839432521) := hBridge9.trans hBridge8
  have hInt11 : (437337975130406582996538949502005024700716665955215192116766976782823592579807277797259897775224481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1999960817911791662222365360532593212917361993616284726267863288770337920954649882220964478033438279326830422223661426746601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (180878209586620698730300753790902346648183441658025206573112793925362964680771192911521 : Int) * (3667301048501625598281 : Int) * (1999960817911791662222365360532593212917361993616284726267863288770337920954649882220964478033438279326830422223661426746601 : Int) = (663334847668110875332008941426171521411969091300964571619537590636907953175484840830702856394719787922695401 : Int) * 437337975130406582996538949502005024700716665955215192116766976782823592579807277797259897775224481 * 4573032600965964839432521 := rfl
  have hBridge15 : (q11EdgeS003G035082P06LogP4 * (q11EdgeS003G035082P06LogY ^ 2)) = N3.frac (663334847668110875332008941426171521411969091300964571619537590636907953175484840830702856394719787922695401) (1999960817911791662222365360532593212917361993616284726267863288770337920954649882220964478033438279326830422223661426746601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1999960817911791662222365360532593212917361993616284726267863288770337920954649882220964478033438279326830422223661426746601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1999960817911791662222365360532593212917361993616284726267863288770337920954649882220964478033438279326830422223661426746601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (663334847668110875332008941426171521411969091300964571619537590636907953175484840830702856394719787922695401 : Int) * 1999960817911791662222365360532593212917361993616284726267863288770337920954649882220964478033438279326830422223661426746601 = (663334847668110875332008941426171521411969091300964571619537590636907953175484840830702856394719787922695401 : Int) * 1999960817911791662222365360532593212917361993616284726267863288770337920954649882220964478033438279326830422223661426746601 := rfl
  have hBridge19 : (q11EdgeS003G035082P06LogP4 * (q11EdgeS003G035082P06LogY ^ 2)) = q11EdgeS003G035082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P06LogY ^ 2) 4 q11EdgeS003G035082P06LogP4 q11EdgeS003G035082P06LogP5 q11EdgeS003G035082P06LogP4_exact hBridge19
theorem q11EdgeS003G035082P06LogP6_exact : (q11EdgeS003G035082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G035082P06LogP6 := by
  have hBridge1 : q11EdgeS003G035082P06LogP6 = N3.frac (2432648582360929109107425854401031024854413463091238054209327529289162941171798700538129492896896757287975527378151766704752205681) (9145886020965179026096562444950497704431960548079391991617518982118373944242989508295419389179066177605884596610447731071019465320990992720105611121) := rfl
  have hBridge2 : q11EdgeS003G035082P06LogP5 = N3.frac (663334847668110875332008941426171521411969091300964571619537590636907953175484840830702856394719787922695401) (1999960817911791662222365360532593212917361993616284726267863288770337920954649882220964478033438279326830422223661426746601) := rfl
  have hBridge3 : q11EdgeS003G035082P06LogY = N3.frac (-60558245091) (2138465010461) := rfl
  have hInt4 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60558245091 : Int) * (-60558245091 : Int) * (4573032600965964839432521 : Int) = (3667301048501625598281 : Int) * 2138465010461 * 2138465010461 := rfl
  have hBridge8 : (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) = N3.frac (3667301048501625598281) (4573032600965964839432521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P06LogY ^ 2) = (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) := pow_two q11EdgeS003G035082P06LogY
  have hBridge10 : (q11EdgeS003G035082P06LogY ^ 2) = N3.frac (3667301048501625598281) (4573032600965964839432521) := hBridge9.trans hBridge8
  have hInt11 : (1999960817911791662222365360532593212917361993616284726267863288770337920954649882220964478033438279326830422223661426746601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9145886020965179026096562444950497704431960548079391991617518982118373944242989508295419389179066177605884596610447731071019465320990992720105611121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (663334847668110875332008941426171521411969091300964571619537590636907953175484840830702856394719787922695401 : Int) * (3667301048501625598281 : Int) * (9145886020965179026096562444950497704431960548079391991617518982118373944242989508295419389179066177605884596610447731071019465320990992720105611121 : Int) = (2432648582360929109107425854401031024854413463091238054209327529289162941171798700538129492896896757287975527378151766704752205681 : Int) * 1999960817911791662222365360532593212917361993616284726267863288770337920954649882220964478033438279326830422223661426746601 * 4573032600965964839432521 := rfl
  have hBridge15 : (q11EdgeS003G035082P06LogP5 * (q11EdgeS003G035082P06LogY ^ 2)) = N3.frac (2432648582360929109107425854401031024854413463091238054209327529289162941171798700538129492896896757287975527378151766704752205681) (9145886020965179026096562444950497704431960548079391991617518982118373944242989508295419389179066177605884596610447731071019465320990992720105611121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9145886020965179026096562444950497704431960548079391991617518982118373944242989508295419389179066177605884596610447731071019465320990992720105611121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9145886020965179026096562444950497704431960548079391991617518982118373944242989508295419389179066177605884596610447731071019465320990992720105611121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2432648582360929109107425854401031024854413463091238054209327529289162941171798700538129492896896757287975527378151766704752205681 : Int) * 9145886020965179026096562444950497704431960548079391991617518982118373944242989508295419389179066177605884596610447731071019465320990992720105611121 = (2432648582360929109107425854401031024854413463091238054209327529289162941171798700538129492896896757287975527378151766704752205681 : Int) * 9145886020965179026096562444950497704431960548079391991617518982118373944242989508295419389179066177605884596610447731071019465320990992720105611121 := rfl
  have hBridge19 : (q11EdgeS003G035082P06LogP5 * (q11EdgeS003G035082P06LogY ^ 2)) = q11EdgeS003G035082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P06LogY ^ 2) 5 q11EdgeS003G035082P06LogP5 q11EdgeS003G035082P06LogP6 q11EdgeS003G035082P06LogP5_exact hBridge19
def q11EdgeS003G035082P06LogPositive : QI := ⟨((699833563051 : Rat) / 1099511627776), ((699833563053 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G035082P06LogPositive_exact : logPos q11EdgeS003G035082P06LogArgument q11EdgeS003G035082P06LogK = q11EdgeS003G035082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G035082P06LogArgument q11EdgeS003G035082P06LogK q11EdgeS003G035082P06LogDown q11EdgeS003G035082P06LogUp q11EdgeS003G035082P06LogY q11EdgeS003G035082P06LogH0 q11EdgeS003G035082P06LogP6 q11EdgeS003G035082P06LogPositive
    q11EdgeS003G035082P06LogDown_exact q11EdgeS003G035082P06LogUp_exact q11EdgeS003G035082P06LogY_exact q11EdgeS003G035082P06LogH0_exact q11EdgeS003G035082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P06LogDown = N3.frac (1038953382685) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G035082P06LogUp = N3.frac (519476691343) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G035082P06LogY = N3.frac (-60558245091) (2138465010461) := rfl
  have hBridge7 : q11EdgeS003G035082P06LogH0 = N3.frac (770190841408196665394345375089611874604164619796517851830299568900232357523796433416231384467274549287326052744353751818089452) (769984914896039789955610663805048386973184367542269619613127366176580099567540204655071324042873737540829712556109649297441385) := rfl
  have hBridge8 : q11EdgeS003G035082P06LogP6 = N3.frac (2432648582360929109107425854401031024854413463091238054209327529289162941171798700538129492896896757287975527378151766704752205681) (9145886020965179026096562444950497704431960548079391991617518982118373944242989508295419389179066177605884596610447731071019465320990992720105611121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1038953382685 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1038953382684 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G035082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2138465010461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2138465010460 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-60558245091 : Int) * 1 < (0 : Int) * 2138465010461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60558245090 rfl
  have hBridge16 : q11EdgeS003G035082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G035082P06LogY) = N3.frac (60558245091) (2138465010461) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-60558245091) (2138465010461))
  have hInt18 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (769984914896039789955610663805048386973184367542269619613127366176580099567540204655071324042873737540829712556109649297441385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1646585799087971924154897200899505952913221884662761270965668903883725740194904285323745179866045107962752579675920644234316032674559328485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-60558245091 : Int) * (770190841408196665394345375089611874604164619796517851830299568900232357523796433416231384467274549287326052744353751818089452 : Int) * (1646585799087971924154897200899505952913221884662761270965668903883725740194904285323745179866045107962752579675920644234316032674559328485 : Int) = (-46641405740841085239279685390179041990342959654948358619496104233411912433774802279611802598135462624528450482122167669005247881577880132 : Int) * 2138465010461 * 769984914896039789955610663805048386973184367542269619613127366176580099567540204655071324042873737540829712556109649297441385 := rfl
  have hBridge22 : (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogH0) = N3.frac (-46641405740841085239279685390179041990342959654948358619496104233411912433774802279611802598135462624528450482122167669005247881577880132) (1646585799087971924154897200899505952913221884662761270965668903883725740194904285323745179866045107962752579675920644234316032674559328485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1646585799087971924154897200899505952913221884662761270965668903883725740194904285323745179866045107962752579675920644234316032674559328485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1646585799087971924154897200899505952913221884662761270965668903883725740194904285323745179866045107962752579675920644234316032674559328485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-46641405740841085239279685390179041990342959654948358619496104233411912433774802279611802598135462624528450482122167669005247881577880132 : Int) * (1646585799087971924154897200899505952913221884662761270965668903883725740194904285323745179866045107962752579675920644234316032674559328485 : Int) = (-93282811481682170478559370780358083980685919309896717238992208466823824867549604559223605196270925249056900964244335338010495763155760264 : Int) * 1 * 1646585799087971924154897200899505952913221884662761270965668903883725740194904285323745179866045107962752579675920644234316032674559328485 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogH0)) = N3.frac (-93282811481682170478559370780358083980685919309896717238992208466823824867549604559223605196270925249056900964244335338010495763155760264) (1646585799087971924154897200899505952913221884662761270965668903883725740194904285323745179866045107962752579675920644234316032674559328485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9145886020965179026096562444950497704431960548079391991617518982118373944242989508295419389179066177605884596610447731071019465320990992720105611121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19558157245498415231358323200837205810135248999511336288812877354406634608615894389582877270359193983696179287825719872366681355641587629970087420530894062936781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60558245091 : Int) * (2432648582360929109107425854401031024854413463091238054209327529289162941171798700538129492896896757287975527378151766704752205681 : Int) * (19558157245498415231358323200837205810135248999511336288812877354406634608615894389582877270359193983696179287825719872366681355641587629970087420530894062936781 : Int) = (147316929070886844411803775138927717806228483090929276581434400736986610401716200444503359421545817421168362454176095326701037506052840561971 : Int) * 2138465010461 * 9145886020965179026096562444950497704431960548079391991617518982118373944242989508295419389179066177605884596610447731071019465320990992720105611121 := rfl
  have hBridge32 : ((-q11EdgeS003G035082P06LogY) * q11EdgeS003G035082P06LogP6) = N3.frac (147316929070886844411803775138927717806228483090929276581434400736986610401716200444503359421545817421168362454176095326701037506052840561971) (19558157245498415231358323200837205810135248999511336288812877354406634608615894389582877270359193983696179287825719872366681355641587629970087420530894062936781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2138465010461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-60558245091 : Int) * (-60558245091 : Int) * (4573032600965964839432521 : Int) = (3667301048501625598281 : Int) * 2138465010461 * 2138465010461 := rfl
  have hBridge37 : (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) = N3.frac (3667301048501625598281) (4573032600965964839432521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G035082P06LogY ^ 2) = (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogY) := pow_two q11EdgeS003G035082P06LogY
  have hBridge39 : (q11EdgeS003G035082P06LogY ^ 2) = N3.frac (3667301048501625598281) (4573032600965964839432521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4573032600965964839432521 - (3667301048501625598281 : Int) * 1) * (4573032600965964839432521 : Int) = (4569365299917463213834240 : Int) * 1 * 4573032600965964839432521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G035082P06LogY ^ 2)) = N3.frac (4569365299917463213834240) (4573032600965964839432521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19558157245498415231358323200837205810135248999511336288812877354406634608615894389582877270359193983696179287825719872366681355641587629970087420530894062936781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4573032600965964839432521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19542472762829731578194072984214358652245591430171939677180785225721690639016716780183625192049893334013911831947461804110034986398875600356236971388038692208640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4569365299917463213834240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (147316929070886844411803775138927717806228483090929276581434400736986610401716200444503359421545817421168362454176095326701037506052840561971 : Int) * 4573032600965964839432521 * (19542472762829731578194072984214358652245591430171939677180785225721690639016716780183625192049893334013911831947461804110034986398875600356236971388038692208640 : Int) = (147316929070886844411803775138927717806228483090929276581434400736986610401716200444503359421545817421168362454176095326701037506052840561971 : Int) * 19558157245498415231358323200837205810135248999511336288812877354406634608615894389582877270359193983696179287825719872366681355641587629970087420530894062936781 * (4569365299917463213834240 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G035082P06LogY) * q11EdgeS003G035082P06LogP6) / ((1 : Rat) - (q11EdgeS003G035082P06LogY ^ 2))) = N3.frac (147316929070886844411803775138927717806228483090929276581434400736986610401716200444503359421545817421168362454176095326701037506052840561971) (19542472762829731578194072984214358652245591430171939677180785225721690639016716780183625192049893334013911831947461804110034986398875600356236971388038692208640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19542472762829731578194072984214358652245591430171939677180785225721690639016716780183625192049893334013911831947461804110034986398875600356236971388038692208640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9771236381414865789097036492107179326122795715085969838590392612860845319508358390091812596024946667006955915973730902055017493199437800178118485694019346104320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (147316929070886844411803775138927717806228483090929276581434400736986610401716200444503359421545817421168362454176095326701037506052840561971 : Int) * (9771236381414865789097036492107179326122795715085969838590392612860845319508358390091812596024946667006955915973730902055017493199437800178118485694019346104320 : Int) = (147316929070886844411803775138927717806228483090929276581434400736986610401716200444503359421545817421168362454176095326701037506052840561971 : Int) * 1 * 19542472762829731578194072984214358652245591430171939677180785225721690639016716780183625192049893334013911831947461804110034986398875600356236971388038692208640 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G035082P06LogY) * q11EdgeS003G035082P06LogP6) / ((1 : Rat) - (q11EdgeS003G035082P06LogY ^ 2)))) = N3.frac (147316929070886844411803775138927717806228483090929276581434400736986610401716200444503359421545817421168362454176095326701037506052840561971) (9771236381414865789097036492107179326122795715085969838590392612860845319508358390091812596024946667006955915973730902055017493199437800178118485694019346104320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G035082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G035082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G035082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G035082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((519476691343 : Int) * 1099511627776 - (1038953382685 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G035082P06LogUp - q11EdgeS003G035082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1038953382685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1038953382685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1038953382685 : Int) = (1 : Int) * 1099511627776 * (1038953382685 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G035082P06LogUp - q11EdgeS003G035082P06LogDown) / q11EdgeS003G035082P06LogDown) = N3.frac (1) (1038953382685) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1646585799087971924154897200899505952913221884662761270965668903883725740194904285323745179866045107962752579675920644234316032674559328485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9771236381414865789097036492107179326122795715085969838590392612860845319508358390091812596024946667006955915973730902055017493199437800178118485694019346104320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (752385201368944665760471809892252808111455270061619677571460231190285089602143596037069569893920893359535605529977279458236346976356710613715123398439489650032640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-93282811481682170478559370780358083980685919309896717238992208466823824867549604559223605196270925249056900964244335338010495763155760264 : Int) * 9771236381414865789097036492107179326122795715085969838590392612860845319508358390091812596024946667006955915973730902055017493199437800178118485694019346104320 - (147316929070886844411803775138927717806228483090929276581434400736986610401716200444503359421545817421168362454176095326701037506052840561971 : Int) * 1646585799087971924154897200899505952913221884662761270965668903883725740194904285323745179866045107962752579675920644234316032674559328485) * (752385201368944665760471809892252808111455270061619677571460231190285089602143596037069569893920893359535605529977279458236346976356710613715123398439489650032640 : Int) = (-42624324186314083206264311516217701176000194726878029119062602530102083891533377306086268926812724409423204159350761132337586920433779186681412463238291690735703 : Int) * 1646585799087971924154897200899505952913221884662761270965668903883725740194904285323745179866045107962752579675920644234316032674559328485 * 9771236381414865789097036492107179326122795715085969838590392612860845319508358390091812596024946667006955915973730902055017493199437800178118485694019346104320 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082P06LogY) * q11EdgeS003G035082P06LogP6) / ((1 : Rat) - (q11EdgeS003G035082P06LogY ^ 2))))) = N3.frac (-42624324186314083206264311516217701176000194726878029119062602530102083891533377306086268926812724409423204159350761132337586920433779186681412463238291690735703) (752385201368944665760471809892252808111455270061619677571460231190285089602143596037069569893920893359535605529977279458236346976356710613715123398439489650032640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G035082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (752385201368944665760471809892252808111455270061619677571460231190285089602143596037069569893920893359535605529977279458236346976356710613715123398439489650032640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (71753044258970705581710034360146790324349905973588912732263587111500271759237632373530346860305871330216942360875823922942766854892417012568962421268414464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-42624324186314083206264311516217701176000194726878029119062602530102083891533377306086268926812724409423204159350761132337586920433779186681412463238291690735703 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 752385201368944665760471809892252808111455270061619677571460231190285089602143596037069569893920893359535605529977279458236346976356710613715123398439489650032640) * (71753044258970705581710034360146790324349905973588912732263587111500271759237632373530346860305871330216942360875823922942766854892417012568962421268414464000000000000000000000 : Int) = (45670448001632367689414487059029814702182736538088610195056269856979288448771888441446451589433042267038943235671197972690815808768408859833061728639898271184458249186925473113 : Int) * 752385201368944665760471809892252808111455270061619677571460231190285089602143596037069569893920893359535605529977279458236346976356710613715123398439489650032640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082P06LogY) * q11EdgeS003G035082P06LogP6) / ((1 : Rat) - (q11EdgeS003G035082P06LogY ^ 2))))) + ((q11EdgeS003G035082P06LogK : Rat) * L2.lo)) = N3.frac (45670448001632367689414487059029814702182736538088610195056269856979288448771888441446451589433042267038943235671197972690815808768408859833061728639898271184458249186925473113) (71753044258970705581710034360146790324349905973588912732263587111500271759237632373530346860305871330216942360875823922942766854892417012568962421268414464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1646585799087971924154897200899505952913221884662761270965668903883725740194904285323745179866045107962752579675920644234316032674559328485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9771236381414865789097036492107179326122795715085969838590392612860845319508358390091812596024946667006955915973730902055017493199437800178118485694019346104320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (752385201368944665760471809892252808111455270061619677571460231190285089602143596037069569893920893359535605529977279458236346976356710613715123398439489650032640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-93282811481682170478559370780358083980685919309896717238992208466823824867549604559223605196270925249056900964244335338010495763155760264 : Int) * 9771236381414865789097036492107179326122795715085969838590392612860845319508358390091812596024946667006955915973730902055017493199437800178118485694019346104320 + (147316929070886844411803775138927717806228483090929276581434400736986610401716200444503359421545817421168362454176095326701037506052840561971 : Int) * 1646585799087971924154897200899505952913221884662761270965668903883725740194904285323745179866045107962752579675920644234316032674559328485) * (752385201368944665760471809892252808111455270061619677571460231190285089602143596037069569893920893359535605529977279458236346976356710613715123398439489650032640 : Int) = (-42624324186314083183577504439301127136582413355483160576903416134098975297992479592590330924948429540969686808432705249477659102490660506369452687306154244192169 : Int) * 1646585799087971924154897200899505952913221884662761270965668903883725740194904285323745179866045107962752579675920644234316032674559328485 * 9771236381414865789097036492107179326122795715085969838590392612860845319508358390091812596024946667006955915973730902055017493199437800178118485694019346104320 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P06LogY) * q11EdgeS003G035082P06LogP6) / ((1 : Rat) - (q11EdgeS003G035082P06LogY ^ 2))))) = N3.frac (-42624324186314083183577504439301127136582413355483160576903416134098975297992479592590330924948429540969686808432705249477659102490660506369452687306154244192169) (752385201368944665760471809892252808111455270061619677571460231190285089602143596037069569893920893359535605529977279458236346976356710613715123398439489650032640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (752385201368944665760471809892252808111455270061619677571460231190285089602143596037069569893920893359535605529977279458236346976356710613715123398439489650032640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1038953382685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (150477040273788933152094361978450561622291054012323935514292046238057017920428719207413913978784178671907121105995455891647269395271342122743024679687897930006528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-42624324186314083183577504439301127136582413355483160576903416134098975297992479592590330924948429540969686808432705249477659102490660506369452687306154244192169 : Int) * 1038953382685 + (1 : Int) * 752385201368944665760471809892252808111455270061619677571460231190285089602143596037069569893920893359535605529977279458236346976356710613715123398439489650032640) * (150477040273788933152094361978450561622291054012323935514292046238057017920428719207413913978784178671907121105995455891647269395271342122743024679687897930006528 : Int) = (-8524864837117981418137255951336214400554645720562086627086425692911766801684747040371086210409139587405205429023535630050970649130654068454369007051148622118485 : Int) * 752385201368944665760471809892252808111455270061619677571460231190285089602143596037069569893920893359535605529977279458236346976356710613715123398439489650032640 * 1038953382685 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P06LogY) * q11EdgeS003G035082P06LogP6) / ((1 : Rat) - (q11EdgeS003G035082P06LogY ^ 2))))) + ((q11EdgeS003G035082P06LogUp - q11EdgeS003G035082P06LogDown) / q11EdgeS003G035082P06LogDown)) = N3.frac (-8524864837117981418137255951336214400554645720562086627086425692911766801684747040371086210409139587405205429023535630050970649130654068454369007051148622118485) (150477040273788933152094361978450561622291054012323935514292046238057017920428719207413913978784178671907121105995455891647269395271342122743024679687897930006528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G035082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (150477040273788933152094361978450561622291054012323935514292046238057017920428719207413913978784178671907121105995455891647269395271342122743024679687897930006528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (71753044258970705581710034360146790324349905973588912732263587111500271759237632373530346860305871330216942360875823922942766854892417012568962421268414464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8524864837117981418137255951336214400554645720562086627086425692911766801684747040371086210409139587405205429023535630050970649130654068454369007051148622118485 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 150477040273788933152094361978450561622291054012323935514292046238057017920428719207413913978784178671907121105995455891647269395271342122743024679687897930006528) * (71753044258970705581710034360146790324349905973588912732263587111500271759237632373530346860305871330216942360875823922942766854892417012568962421268414464000000000000000000000 : Int) = (45670448001701430505684401396274380078367909375723636057916179804909135170486013343734995573309191451116611099910604927975150876547042561526387131372642992669309430541299356327 : Int) * 150477040273788933152094361978450561622291054012323935514292046238057017920428719207413913978784178671907121105995455891647269395271342122743024679687897930006528 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P06LogY) * q11EdgeS003G035082P06LogP6) / ((1 : Rat) - (q11EdgeS003G035082P06LogY ^ 2))))) + ((q11EdgeS003G035082P06LogUp - q11EdgeS003G035082P06LogDown) / q11EdgeS003G035082P06LogDown)) + ((q11EdgeS003G035082P06LogK : Rat) * L2.hi)) = N3.frac (45670448001701430505684401396274380078367909375723636057916179804909135170486013343734995573309191451116611099910604927975150876547042561526387131372642992669309430541299356327) (71753044258970705581710034360146790324349905973588912732263587111500271759237632373530346860305871330216942360875823922942766854892417012568962421268414464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (71753044258970705581710034360146790324349905973588912732263587111500271759237632373530346860305871330216942360875823922942766854892417012568962421268414464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (699833563051 : Int) * 71753044258970705581710034360146790324349905973588912732263587111500271759237632373530346860305871330216942360875823922942766854892417012568962421268414464000000000000000000000 ≤ (45670448001632367689414487059029814702182736538088610195056269856979288448771888441446451589433042267038943235671197972690815808768408859833061728639898271184458249186925473113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22402046237443706848793334441390648446400919922742365614463753205348760991258868112937851270925975417279553914889091456601870093083902748344389502527595452227455439273551986688 rfl
  have hInt115 : (45670448001632367689414487059029814702182736538088610195056269856979288448771888441446451589433042267038943235671197972690815808768408859833061728639898271184458249186925473113 : Int) * 1099511627776 < ((699833563051 : Int)+1) * 71753044258970705581710034360146790324349905973588912732263587111500271759237632373530346860305871330216942360875823922942766854892417012568962421268414464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49350998021526998732916699918756141877948986050846547117799833906151510767978764260592495589379895912937388445986732466340896761808514264224572918740819011772544560726448013311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082P06LogY) * q11EdgeS003G035082P06LogP6) / ((1 : Rat) - (q11EdgeS003G035082P06LogY ^ 2))))) + ((q11EdgeS003G035082P06LogK : Rat) * L2.lo))) = N3.frac (699833563051) 1099511627776 := root129_rdn_cert (699833563051 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (71753044258970705581710034360146790324349905973588912732263587111500271759237632373530346860305871330216942360875823922942766854892417012568962421268414464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((699833563053 : Int)-1) * 71753044258970705581710034360146790324349905973588912732263587111500271759237632373530346860305871330216942360875823922942766854892417012568962421268414464000000000000000000000 < (45670448001701430505684401396274380078367909375723636057916179804909135170486013343734995573309191451116611099910604927975150876547042561526387131372642992669309430541299356327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26584371514201330786935599460253030026039254614111982383321336539923245478675179088044191778470958706818333123588562820743933020272106848906334497339663124291664069200814538751 rfl
  have hInt119 : (45670448001701430505684401396274380078367909375723636057916179804909135170486013343734995573309191451116611099910604927975150876547042561526387131372642992669309430541299356327 : Int) * 1099511627776 ≤ (699833563053 : Int) * 71753044258970705581710034360146790324349905973588912732263587111500271759237632373530346860305871330216942360875823922942766854892417012568962421268414464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45168672744769374794774434899893760298310651359476930348942250571577026280562453285486155081834912623398609237287261102198833834620310163662627923928751339708335930799185461248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P06LogY) * q11EdgeS003G035082P06LogP6) / ((1 : Rat) - (q11EdgeS003G035082P06LogY ^ 2))))) + ((q11EdgeS003G035082P06LogUp - q11EdgeS003G035082P06LogDown) / q11EdgeS003G035082P06LogDown)) + ((q11EdgeS003G035082P06LogK : Rat) * L2.hi))) = N3.frac (699833563053) 1099511627776 := root129_rup_cert (699833563053 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G035082P06LogPositive.lo = N3.frac (699833563051) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G035082P06LogPositive.hi = N3.frac (699833563053) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (699833563051 : Int) * 1099511627776 = (699833563051 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082P06LogY) * q11EdgeS003G035082P06LogP6) / ((1 : Rat) - (q11EdgeS003G035082P06LogY ^ 2))))) + ((q11EdgeS003G035082P06LogK : Rat) * L2.lo))) = q11EdgeS003G035082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (699833563053 : Int) * 1099511627776 = (699833563053 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G035082P06LogY * q11EdgeS003G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P06LogY) * q11EdgeS003G035082P06LogP6) / ((1 : Rat) - (q11EdgeS003G035082P06LogY ^ 2))))) + ((q11EdgeS003G035082P06LogUp - q11EdgeS003G035082P06LogDown) / q11EdgeS003G035082P06LogDown)) + ((q11EdgeS003G035082P06LogK : Rat) * L2.hi))) = q11EdgeS003G035082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G035082P06LogValue : QI := ⟨((699833563051 : Rat) / 1099511627776), ((699833563053 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G035082P06LogValue_exact : logI q11EdgeS003G035082P06LogArgument = q11EdgeS003G035082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G035082P06LogArgument q11EdgeS003G035082P06LogK q11EdgeS003G035082P06LogPositive q11EdgeS003G035082P06LogValue q11EdgeS003G035082P06LogK_exact q11EdgeS003G035082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P06LogArgument = N3.frac (51988706246092066819473008034479626928187201) (27509505230580133188872563402957830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27509505230580133188872563402957830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27509505230580133188872563402957830024999999 rfl
  have hInt7 : (0 : Int) * 27509505230580133188872563402957830025000000 < (51988706246092066819473008034479626928187201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51988706246092066819473008034479626928187200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G035082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082P06LogPositive.lo = N3.frac (699833563051) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G035082P06LogPositive.hi = N3.frac (699833563053) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G035082P06LogValue.lo = N3.frac (699833563051) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G035082P06LogValue.hi = N3.frac (699833563053) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (699833563051 : Int) * 1099511627776 = (699833563051 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G035082P06LogPositive.lo = q11EdgeS003G035082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (699833563053 : Int) * 1099511627776 = (699833563053 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G035082P06LogPositive.hi = q11EdgeS003G035082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G035082P06AtanMagnitude : Rat := ((2250085997191313055883 : Rat) / 844769744650000000000)
def q11EdgeS003G035082P06AtanReduced : Rat := ((844769744650000000000 : Rat) / 2250085997191313055883)
def q11EdgeS003G035082P06AtanRatio : Rat := ((-560546507891313055883 : Rat) / 5344941739032626111766)
def q11EdgeS003G035082P06AtanDown : Rat := ((-115310406255 : Rat) / 1099511627776)
def q11EdgeS003G035082P06AtanUp : Rat := ((-57655203127 : Rat) / 549755813888)
def q11EdgeS003G035082P06AtanIndex : Nat := 2
theorem q11EdgeS003G035082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G035082P06AtanArgument = q11EdgeS003G035082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G035082P06AtanArgument = N3.frac (2250085997191313055883) (844769744650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (844769744650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844769744649999999999 rfl
  have hInt5 : (0 : Int) * 844769744650000000000 ≤ (2250085997191313055883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2250085997191313055883 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G035082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G035082P06AtanMagnitude = N3.frac (2250085997191313055883) (844769744650000000000) := rfl
  have hInt8 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2250085997191313055883 : Int) * 844769744650000000000 = (2250085997191313055883 : Int) * 844769744650000000000 := rfl
  have hBridge11 : q11EdgeS003G035082P06AtanArgument = q11EdgeS003G035082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G035082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G035082P06AtanMagnitude = q11EdgeS003G035082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G035082P06AtanMagnitude = N3.frac (2250085997191313055883) (844769744650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (844769744650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844769744649999999999 rfl
  have hInt5 : (1 : Int) * 844769744650000000000 < (2250085997191313055883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1405316252541313055882 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G035082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2250085997191313055883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2250085997191313055883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 844769744650000000000 * (2250085997191313055883 : Int) = (844769744650000000000 : Int) * 1 * (2250085997191313055883 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G035082P06AtanMagnitude) = N3.frac (844769744650000000000) (2250085997191313055883) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G035082P06AtanReduced = N3.frac (844769744650000000000) (2250085997191313055883) := rfl
  have hInt14 : (2250085997191313055883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2250085997191313055883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (844769744650000000000 : Int) * 2250085997191313055883 = (844769744650000000000 : Int) * 2250085997191313055883 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G035082P06AtanMagnitude) = q11EdgeS003G035082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G035082P06AtanIndex_exact : atIdx q11EdgeS003G035082P06AtanReduced = q11EdgeS003G035082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G035082P06AtanReduced = N3.frac (844769744650000000000) (2250085997191313055883) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2250085997191313055883 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2250085997191313055882 rfl
  have hInt12 : (1 : Int) * 2250085997191313055883 ≤ (844769744650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4508071960008686944117 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G035082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2250085997191313055883 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2250085997191313055882 rfl
  have hInt24 : (3 : Int) * 2250085997191313055883 ≤ (844769744650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7899965626060832351 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G035082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2250085997191313055883 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2250085997191313055882 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (844769744650000000000 : Int) * 8 < (5 : Int) * 2250085997191313055883 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4492272028756565279414 rfl
  have hBridge37 : q11EdgeS003G035082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G035082P06AtanIndex]
theorem q11EdgeS003G035082P06AtanRatio_exact : (q11EdgeS003G035082P06AtanReduced - (q11EdgeS003G035082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G035082P06AtanReduced * ((q11EdgeS003G035082P06AtanIndex : Rat) / 4)) = q11EdgeS003G035082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G035082P06AtanReduced = N3.frac (844769744650000000000) (2250085997191313055883) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G035082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G035082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G035082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G035082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2250085997191313055883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4500171994382626111766 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((844769744650000000000 : Int) * 2 - (1 : Int) * 2250085997191313055883) * (4500171994382626111766 : Int) = (-560546507891313055883 : Int) * 2250085997191313055883 * 2 := rfl
  have hBridge16 : (q11EdgeS003G035082P06AtanReduced - ((q11EdgeS003G035082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-560546507891313055883) (4500171994382626111766) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2250085997191313055883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2250085997191313055883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (844769744650000000000 : Int) * (1 : Int) * (2250085997191313055883 : Int) = (422384872325000000000 : Int) * 2250085997191313055883 * 2 := rfl
  have hBridge22 : (q11EdgeS003G035082P06AtanReduced * ((q11EdgeS003G035082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (422384872325000000000) (2250085997191313055883) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2250085997191313055883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2250085997191313055883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2250085997191313055883 + (422384872325000000000 : Int) * 1) * (2250085997191313055883 : Int) = (2672470869516313055883 : Int) * 1 * 2250085997191313055883 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G035082P06AtanReduced * ((q11EdgeS003G035082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2672470869516313055883) (2250085997191313055883) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4500171994382626111766 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2250085997191313055883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5344941739032626111766 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2672470869516313055883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-560546507891313055883 : Int) * 2250085997191313055883 * (5344941739032626111766 : Int) = (-560546507891313055883 : Int) * 4500171994382626111766 * (2672470869516313055883 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082P06AtanReduced - ((q11EdgeS003G035082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082P06AtanReduced * ((q11EdgeS003G035082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-560546507891313055883) (5344941739032626111766) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G035082P06AtanRatio = N3.frac (-560546507891313055883) (5344941739032626111766) := rfl
  have hInt35 : (5344941739032626111766 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5344941739032626111766 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-560546507891313055883 : Int) * 5344941739032626111766 = (-560546507891313055883 : Int) * 5344941739032626111766 := rfl
  have hBridge38 : ((q11EdgeS003G035082P06AtanReduced - ((q11EdgeS003G035082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082P06AtanReduced * ((q11EdgeS003G035082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G035082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G035082P06AtanDown_exact : rdn q11EdgeS003G035082P06AtanRatio = q11EdgeS003G035082P06AtanDown := by
  have hBridge1 : q11EdgeS003G035082P06AtanRatio = N3.frac (-560546507891313055883) (5344941739032626111766) := rfl
  have hInt2 : 0 < (5344941739032626111766 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-115310406255 : Int) * 5344941739032626111766 ≤ (-560546507891313055883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1428260283340312490122 rfl
  have hInt4 : (-560546507891313055883 : Int) * 1099511627776 < ((-115310406255 : Int)+1) * 5344941739032626111766 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3916681455692313621643 rfl
  have hBridge5 : (rdn q11EdgeS003G035082P06AtanRatio) = N3.frac (-115310406255) 1099511627776 := root129_rdn_cert (-115310406255 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082P06AtanDown = N3.frac (-115310406255) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-115310406255 : Int) * 1099511627776 = (-115310406255 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G035082P06AtanRatio) = q11EdgeS003G035082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G035082P06AtanUp_exact : rup q11EdgeS003G035082P06AtanRatio = q11EdgeS003G035082P06AtanUp := by
  have hBridge1 : q11EdgeS003G035082P06AtanRatio = N3.frac (-560546507891313055883) (5344941739032626111766) := rfl
  have hInt2 : 0 < (5344941739032626111766 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-115310406254 : Int)-1) * 5344941739032626111766 < (-560546507891313055883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1428260283340312490121 rfl
  have hInt4 : (-560546507891313055883 : Int) * 1099511627776 ≤ (-115310406254 : Int) * 5344941739032626111766 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3916681455692313621644 rfl
  have hBridge5 : (rup q11EdgeS003G035082P06AtanRatio) = N3.frac (-115310406254) 1099511627776 := root129_rup_cert (-115310406254 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082P06AtanUp = N3.frac (-57655203127) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-115310406254 : Int) * 549755813888 = (-57655203127 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G035082P06AtanRatio) = q11EdgeS003G035082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G035082P06AtanH0 : Rat := ((18009913758844692579309363517232236108958725231231461308099577146897042494481893637314701349822411762954528146279405420907 : Rat) / (7 * 2 ^ 400))
def q11EdgeS003G035082P06AtanH1 : Rat := ((14854007817104238264429837163042860082292632456032269943780936649852147136833480305166880032168927 : Rat) / (21 * 2 ^ 320))
def q11EdgeS003G035082P06AtanH2 : Rat := ((12271588953582103243898062276702090952995044606660430299822095045228350807 : Rat) / (35 * 2 ^ 240))
def q11EdgeS003G035082P06AtanH3 : Rat := ((1449111778869945702420427667807803251763882334901 : Rat) / (7 * 2 ^ 160))
def q11EdgeS003G035082P06AtanH4 : Rat := ((1198046873422243875785701 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G035082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082P06AtanP1 : Rat := ((13296489790693143125025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G035082P06AtanP2 : Rat := ((176796640754006985070287659381269422781250625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G035082P06AtanP3 : Rat := ((2350774728814497154641916969248344304749318184401692735190234390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G035082P06AtanP4 : Rat := ((31257052181901403562440577558930823035425331945059548067748373795021783072130039062890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G035082P06AtanP5 : Rat := ((415609075223814846083093400605730541451892931291415092689277017212003999673815115458590223458446080322275390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G035082P06AtanP6 : Rat := ((5526141825632872638983658216486500700421076432514522661691914568142160950120285178319523363802095209739555020358618342126465087890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G035082P06AtanH6_exact : hsum (-q11EdgeS003G035082P06AtanDown ^ 2) 6 0 = q11EdgeS003G035082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G035082P06AtanDown = N3.frac (-115310406255) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-115310406255 : Int) * (-115310406255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13296489790693143125025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P06AtanDown ^ 2) = (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) := pow_two q11EdgeS003G035082P06AtanDown
  have hBridge8 : (q11EdgeS003G035082P06AtanDown ^ 2) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P06AtanDown ^ 2)) = N3.frac (-13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G035082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G035082P06AtanH5_exact : hsum (-q11EdgeS003G035082P06AtanDown ^ 2) 5 1 = q11EdgeS003G035082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G035082P06AtanDown = N3.frac (-115310406255) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-115310406255 : Int) * (-115310406255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13296489790693143125025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P06AtanDown ^ 2) = (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) := pow_two q11EdgeS003G035082P06AtanDown
  have hBridge8 : (q11EdgeS003G035082P06AtanDown ^ 2) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P06AtanDown ^ 2)) = N3.frac (-13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13296489790693143125025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P06AtanDown ^ 2)) * q11EdgeS003G035082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082P06AtanDown ^ 2)) * q11EdgeS003G035082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082P06AtanDown ^ 2)) * q11EdgeS003G035082P06AtanH6)) = q11EdgeS003G035082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P06AtanDown ^ 2) 5 0 q11EdgeS003G035082P06AtanH6 q11EdgeS003G035082P06AtanH5 q11EdgeS003G035082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5eb9dd104d742f42 : q11EdgeS003G035082P06AtanH4 = N3.frac (1198046873422243875785701) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G035082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P06AtanH4_exact : hsum (-q11EdgeS003G035082P06AtanDown ^ 2) 4 2 = q11EdgeS003G035082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G035082P06AtanDown = N3.frac (-115310406255) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-115310406255 : Int) * (-115310406255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13296489790693143125025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P06AtanDown ^ 2) = (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) := pow_two q11EdgeS003G035082P06AtanDown
  have hBridge8 : (q11EdgeS003G035082P06AtanDown ^ 2) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P06AtanDown ^ 2)) = N3.frac (-13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P06AtanH4 = N3.frac (1198046873422243875785701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5eb9dd104d742f42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-13296489790693143125025 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1208771799153922102275 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P06AtanDown ^ 2)) * q11EdgeS003G035082P06AtanH5) = N3.frac (-1208771799153922102275) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1208771799153922102275 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1198046873422243875785701 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082P06AtanDown ^ 2)) * q11EdgeS003G035082P06AtanH5)) = N3.frac (1198046873422243875785701) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1198046873422243875785701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1198046873422243875785701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082P06AtanDown ^ 2)) * q11EdgeS003G035082P06AtanH5)) = q11EdgeS003G035082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P06AtanDown ^ 2) 4 1 q11EdgeS003G035082P06AtanH5 q11EdgeS003G035082P06AtanH4 q11EdgeS003G035082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_abb30bc86cef684b : q11EdgeS003G035082P06AtanH3 = N3.frac (1449111778869945702420427667807803251763882334901) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G035082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P06AtanH3_exact : hsum (-q11EdgeS003G035082P06AtanDown ^ 2) 3 3 = q11EdgeS003G035082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G035082P06AtanDown = N3.frac (-115310406255) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-115310406255 : Int) * (-115310406255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13296489790693143125025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P06AtanDown ^ 2) = (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) := pow_two q11EdgeS003G035082P06AtanDown
  have hBridge8 : (q11EdgeS003G035082P06AtanDown ^ 2) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P06AtanDown ^ 2)) = N3.frac (-13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P06AtanH3 = N3.frac (1449111778869945702420427667807803251763882334901) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_abb30bc86cef684b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P06AtanH4 = N3.frac (1198046873422243875785701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5eb9dd104d742f42
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-13296489790693143125025 : Int) * (1198046873422243875785701 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-1769979780136745111893880701211395413150029725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P06AtanDown ^ 2)) * q11EdgeS003G035082P06AtanH4) = N3.frac (-1769979780136745111893880701211395413150029725) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-1769979780136745111893880701211395413150029725 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1449111778869945702420427667807803251763882334901 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082P06AtanDown ^ 2)) * q11EdgeS003G035082P06AtanH4)) = N3.frac (1449111778869945702420427667807803251763882334901) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1449111778869945702420427667807803251763882334901 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1449111778869945702420427667807803251763882334901 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082P06AtanDown ^ 2)) * q11EdgeS003G035082P06AtanH4)) = q11EdgeS003G035082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P06AtanDown ^ 2) 3 2 q11EdgeS003G035082P06AtanH4 q11EdgeS003G035082P06AtanH3 q11EdgeS003G035082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_296e3583c72f2d3c : q11EdgeS003G035082P06AtanH2 = N3.frac (12271588953582103243898062276702090952995044606660430299822095045228350807) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G035082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P06AtanH2_exact : hsum (-q11EdgeS003G035082P06AtanDown ^ 2) 2 4 = q11EdgeS003G035082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G035082P06AtanDown = N3.frac (-115310406255) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-115310406255 : Int) * (-115310406255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13296489790693143125025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P06AtanDown ^ 2) = (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) := pow_two q11EdgeS003G035082P06AtanDown
  have hBridge8 : (q11EdgeS003G035082P06AtanDown ^ 2) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P06AtanDown ^ 2)) = N3.frac (-13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P06AtanH2 = N3.frac (12271588953582103243898062276702090952995044606660430299822095045228350807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_296e3583c72f2d3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P06AtanH3 = N3.frac (1449111778869945702420427667807803251763882334901) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_abb30bc86cef684b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-13296489790693143125025 : Int) * (1449111778869945702420427667807803251763882334901 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-19268099973317412637004045699667731559468534293780481405829672763997525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P06AtanDown ^ 2)) * q11EdgeS003G035082P06AtanH3) = N3.frac (-19268099973317412637004045699667731559468534293780481405829672763997525) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-19268099973317412637004045699667731559468534293780481405829672763997525 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12271588953582103243898062276702090952995044606660430299822095045228350807 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082P06AtanDown ^ 2)) * q11EdgeS003G035082P06AtanH3)) = N3.frac (12271588953582103243898062276702090952995044606660430299822095045228350807) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12271588953582103243898062276702090952995044606660430299822095045228350807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12271588953582103243898062276702090952995044606660430299822095045228350807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082P06AtanDown ^ 2)) * q11EdgeS003G035082P06AtanH3)) = q11EdgeS003G035082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P06AtanDown ^ 2) 2 3 q11EdgeS003G035082P06AtanH3 q11EdgeS003G035082P06AtanH2 q11EdgeS003G035082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8f7f97aaa9db1566 : q11EdgeS003G035082P06AtanH1 = N3.frac (14854007817104238264429837163042860082292632456032269943780936649852147136833480305166880032168927) (((21 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G035082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P06AtanH1_exact : hsum (-q11EdgeS003G035082P06AtanDown ^ 2) 1 5 = q11EdgeS003G035082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G035082P06AtanDown = N3.frac (-115310406255) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-115310406255 : Int) * (-115310406255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13296489790693143125025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P06AtanDown ^ 2) = (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) := pow_two q11EdgeS003G035082P06AtanDown
  have hBridge8 : (q11EdgeS003G035082P06AtanDown ^ 2) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P06AtanDown ^ 2)) = N3.frac (-13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P06AtanH1 = N3.frac (14854007817104238264429837163042860082292632456032269943780936649852147136833480305166880032168927) (((21 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8f7f97aaa9db1566
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P06AtanH2 = N3.frac (12271588953582103243898062276702090952995044606660430299822095045228350807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_296e3583c72f2d3c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((7 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-13296489790693143125025 : Int) * (12271588953582103243898062276702090952995044606660430299822095045228350807 : Int) * (((7 * 2 ^ 320 : Nat) : Int) : Int) = (-32633811447377437445104926714668239975433066821433148616118201634463647877001181664618192129035 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P06AtanDown ^ 2)) * q11EdgeS003G035082P06AtanH2) = N3.frac (-32633811447377437445104926714668239975433066821433148616118201634463647877001181664618192129035) (((7 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 320 : Nat) : Int) + (-32633811447377437445104926714668239975433066821433148616118201634463647877001181664618192129035 : Int) * 3) * (((21 * 2 ^ 320 : Nat) : Int) : Int) = (14854007817104238264429837163042860082292632456032269943780936649852147136833480305166880032168927 : Int) * 3 * ((7 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082P06AtanDown ^ 2)) * q11EdgeS003G035082P06AtanH2)) = N3.frac (14854007817104238264429837163042860082292632456032269943780936649852147136833480305166880032168927) (((21 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt31 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt32 : (14854007817104238264429837163042860082292632456032269943780936649852147136833480305166880032168927 : Int) * ((21 * 2 ^ 320 : Nat) : Int) = (14854007817104238264429837163042860082292632456032269943780936649852147136833480305166880032168927 : Int) * ((21 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082P06AtanDown ^ 2)) * q11EdgeS003G035082P06AtanH2)) = q11EdgeS003G035082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P06AtanDown ^ 2) 1 4 q11EdgeS003G035082P06AtanH2 q11EdgeS003G035082P06AtanH1 q11EdgeS003G035082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8985bcb033c3b910 : q11EdgeS003G035082P06AtanH0 = N3.frac (18009913758844692579309363517232236108958725231231461308099577146897042494481893637314701349822411762954528146279405420907) (((7 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G035082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P06AtanH0_exact : hsum (-q11EdgeS003G035082P06AtanDown ^ 2) 0 6 = q11EdgeS003G035082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G035082P06AtanDown = N3.frac (-115310406255) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-115310406255 : Int) * (-115310406255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13296489790693143125025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P06AtanDown ^ 2) = (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) := pow_two q11EdgeS003G035082P06AtanDown
  have hBridge8 : (q11EdgeS003G035082P06AtanDown ^ 2) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P06AtanDown ^ 2)) = N3.frac (-13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P06AtanH0 = N3.frac (18009913758844692579309363517232236108958725231231461308099577146897042494481893637314701349822411762954528146279405420907) (((7 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8985bcb033c3b910
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P06AtanH1 = N3.frac (14854007817104238264429837163042860082292632456032269943780936649852147136833480305166880032168927) (((21 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8f7f97aaa9db1566
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt22 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-13296489790693143125025 : Int) * (14854007817104238264429837163042860082292632456032269943780936649852147136833480305166880032168927 : Int) * (((7 * 2 ^ 400 : Nat) : Int) : Int) = (-65835387763667548282070686788847011349215318573103281715038348887490859635994725092816123138553057096794057529827032725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((21 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P06AtanDown ^ 2)) * q11EdgeS003G035082P06AtanH1) = N3.frac (-65835387763667548282070686788847011349215318573103281715038348887490859635994725092816123138553057096794057529827032725) (((7 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 400 : Nat) : Int) + (-65835387763667548282070686788847011349215318573103281715038348887490859635994725092816123138553057096794057529827032725 : Int) * 1) * (((7 * 2 ^ 400 : Nat) : Int) : Int) = (18009913758844692579309363517232236108958725231231461308099577146897042494481893637314701349822411762954528146279405420907 : Int) * 1 * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082P06AtanDown ^ 2)) * q11EdgeS003G035082P06AtanH1)) = N3.frac (18009913758844692579309363517232236108958725231231461308099577146897042494481893637314701349822411762954528146279405420907) (((7 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (18009913758844692579309363517232236108958725231231461308099577146897042494481893637314701349822411762954528146279405420907 : Int) * ((7 * 2 ^ 400 : Nat) : Int) = (18009913758844692579309363517232236108958725231231461308099577146897042494481893637314701349822411762954528146279405420907 : Int) * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082P06AtanDown ^ 2)) * q11EdgeS003G035082P06AtanH1)) = q11EdgeS003G035082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P06AtanDown ^ 2) 0 5 q11EdgeS003G035082P06AtanH1 q11EdgeS003G035082P06AtanH0 q11EdgeS003G035082P06AtanH1_exact hBridge33
theorem q11EdgeS003G035082P06AtanP0_exact : (q11EdgeS003G035082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G035082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G035082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_80866792b69ba1bc : q11EdgeS003G035082P06AtanP1 = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G035082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P06AtanP1_exact : (q11EdgeS003G035082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G035082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G035082P06AtanP1 = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_80866792b69ba1bc
  have hBridge2 : q11EdgeS003G035082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082P06AtanDown = N3.frac (-115310406255) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-115310406255 : Int) * (-115310406255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13296489790693143125025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P06AtanDown ^ 2) = (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) := pow_two q11EdgeS003G035082P06AtanDown
  have hBridge10 : (q11EdgeS003G035082P06AtanDown ^ 2) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13296489790693143125025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13296489790693143125025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P06AtanP0 * (q11EdgeS003G035082P06AtanDown ^ 2)) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13296489790693143125025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13296489790693143125025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P06AtanP0 * (q11EdgeS003G035082P06AtanDown ^ 2)) = q11EdgeS003G035082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P06AtanDown ^ 2) 0 q11EdgeS003G035082P06AtanP0 q11EdgeS003G035082P06AtanP1 q11EdgeS003G035082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2d1061159aa038d0 : q11EdgeS003G035082P06AtanP2 = N3.frac (176796640754006985070287659381269422781250625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G035082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P06AtanP2_exact : (q11EdgeS003G035082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G035082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G035082P06AtanP2 = N3.frac (176796640754006985070287659381269422781250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2d1061159aa038d0
  have hBridge2 : q11EdgeS003G035082P06AtanP1 = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_80866792b69ba1bc
  have hBridge3 : q11EdgeS003G035082P06AtanDown = N3.frac (-115310406255) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-115310406255 : Int) * (-115310406255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13296489790693143125025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P06AtanDown ^ 2) = (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) := pow_two q11EdgeS003G035082P06AtanDown
  have hBridge10 : (q11EdgeS003G035082P06AtanDown ^ 2) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13296489790693143125025 : Int) * (13296489790693143125025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (176796640754006985070287659381269422781250625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P06AtanP1 * (q11EdgeS003G035082P06AtanDown ^ 2)) = N3.frac (176796640754006985070287659381269422781250625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (176796640754006985070287659381269422781250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (176796640754006985070287659381269422781250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P06AtanP1 * (q11EdgeS003G035082P06AtanDown ^ 2)) = q11EdgeS003G035082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P06AtanDown ^ 2) 1 q11EdgeS003G035082P06AtanP1 q11EdgeS003G035082P06AtanP2 q11EdgeS003G035082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0013be1946e478e1 : q11EdgeS003G035082P06AtanP3 = N3.frac (2350774728814497154641916969248344304749318184401692735190234390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G035082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P06AtanP3_exact : (q11EdgeS003G035082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G035082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G035082P06AtanP3 = N3.frac (2350774728814497154641916969248344304749318184401692735190234390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0013be1946e478e1
  have hBridge2 : q11EdgeS003G035082P06AtanP2 = N3.frac (176796640754006985070287659381269422781250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2d1061159aa038d0
  have hBridge3 : q11EdgeS003G035082P06AtanDown = N3.frac (-115310406255) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-115310406255 : Int) * (-115310406255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13296489790693143125025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P06AtanDown ^ 2) = (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) := pow_two q11EdgeS003G035082P06AtanDown
  have hBridge10 : (q11EdgeS003G035082P06AtanDown ^ 2) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (176796640754006985070287659381269422781250625 : Int) * (13296489790693143125025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2350774728814497154641916969248344304749318184401692735190234390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P06AtanP2 * (q11EdgeS003G035082P06AtanDown ^ 2)) = N3.frac (2350774728814497154641916969248344304749318184401692735190234390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2350774728814497154641916969248344304749318184401692735190234390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2350774728814497154641916969248344304749318184401692735190234390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P06AtanP2 * (q11EdgeS003G035082P06AtanDown ^ 2)) = q11EdgeS003G035082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P06AtanDown ^ 2) 2 q11EdgeS003G035082P06AtanP2 q11EdgeS003G035082P06AtanP3 q11EdgeS003G035082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0ec8bf45250a21c6 : q11EdgeS003G035082P06AtanP4 = N3.frac (31257052181901403562440577558930823035425331945059548067748373795021783072130039062890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G035082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P06AtanP4_exact : (q11EdgeS003G035082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G035082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G035082P06AtanP4 = N3.frac (31257052181901403562440577558930823035425331945059548067748373795021783072130039062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ec8bf45250a21c6
  have hBridge2 : q11EdgeS003G035082P06AtanP3 = N3.frac (2350774728814497154641916969248344304749318184401692735190234390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0013be1946e478e1
  have hBridge3 : q11EdgeS003G035082P06AtanDown = N3.frac (-115310406255) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-115310406255 : Int) * (-115310406255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13296489790693143125025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P06AtanDown ^ 2) = (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) := pow_two q11EdgeS003G035082P06AtanDown
  have hBridge10 : (q11EdgeS003G035082P06AtanDown ^ 2) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2350774728814497154641916969248344304749318184401692735190234390625 : Int) * (13296489790693143125025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (31257052181901403562440577558930823035425331945059548067748373795021783072130039062890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P06AtanP3 * (q11EdgeS003G035082P06AtanDown ^ 2)) = N3.frac (31257052181901403562440577558930823035425331945059548067748373795021783072130039062890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31257052181901403562440577558930823035425331945059548067748373795021783072130039062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (31257052181901403562440577558930823035425331945059548067748373795021783072130039062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P06AtanP3 * (q11EdgeS003G035082P06AtanDown ^ 2)) = q11EdgeS003G035082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P06AtanDown ^ 2) 3 q11EdgeS003G035082P06AtanP3 q11EdgeS003G035082P06AtanP4 q11EdgeS003G035082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_31bdd056e5d150cd : q11EdgeS003G035082P06AtanP5 = N3.frac (415609075223814846083093400605730541451892931291415092689277017212003999673815115458590223458446080322275390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G035082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P06AtanP5_exact : (q11EdgeS003G035082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G035082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G035082P06AtanP5 = N3.frac (415609075223814846083093400605730541451892931291415092689277017212003999673815115458590223458446080322275390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_31bdd056e5d150cd
  have hBridge2 : q11EdgeS003G035082P06AtanP4 = N3.frac (31257052181901403562440577558930823035425331945059548067748373795021783072130039062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ec8bf45250a21c6
  have hBridge3 : q11EdgeS003G035082P06AtanDown = N3.frac (-115310406255) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-115310406255 : Int) * (-115310406255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13296489790693143125025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P06AtanDown ^ 2) = (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) := pow_two q11EdgeS003G035082P06AtanDown
  have hBridge10 : (q11EdgeS003G035082P06AtanDown ^ 2) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31257052181901403562440577558930823035425331945059548067748373795021783072130039062890625 : Int) * (13296489790693143125025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (415609075223814846083093400605730541451892931291415092689277017212003999673815115458590223458446080322275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P06AtanP4 * (q11EdgeS003G035082P06AtanDown ^ 2)) = N3.frac (415609075223814846083093400605730541451892931291415092689277017212003999673815115458590223458446080322275390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (415609075223814846083093400605730541451892931291415092689277017212003999673815115458590223458446080322275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (415609075223814846083093400605730541451892931291415092689277017212003999673815115458590223458446080322275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P06AtanP4 * (q11EdgeS003G035082P06AtanDown ^ 2)) = q11EdgeS003G035082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P06AtanDown ^ 2) 4 q11EdgeS003G035082P06AtanP4 q11EdgeS003G035082P06AtanP5 q11EdgeS003G035082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b1f46b8729fc9404 : q11EdgeS003G035082P06AtanP6 = N3.frac (5526141825632872638983658216486500700421076432514522661691914568142160950120285178319523363802095209739555020358618342126465087890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G035082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P06AtanP6_exact : (q11EdgeS003G035082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G035082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G035082P06AtanP6 = N3.frac (5526141825632872638983658216486500700421076432514522661691914568142160950120285178319523363802095209739555020358618342126465087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b1f46b8729fc9404
  have hBridge2 : q11EdgeS003G035082P06AtanP5 = N3.frac (415609075223814846083093400605730541451892931291415092689277017212003999673815115458590223458446080322275390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_31bdd056e5d150cd
  have hBridge3 : q11EdgeS003G035082P06AtanDown = N3.frac (-115310406255) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-115310406255 : Int) * (-115310406255 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13296489790693143125025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P06AtanDown ^ 2) = (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanDown) := pow_two q11EdgeS003G035082P06AtanDown
  have hBridge10 : (q11EdgeS003G035082P06AtanDown ^ 2) = N3.frac (13296489790693143125025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (415609075223814846083093400605730541451892931291415092689277017212003999673815115458590223458446080322275390625 : Int) * (13296489790693143125025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5526141825632872638983658216486500700421076432514522661691914568142160950120285178319523363802095209739555020358618342126465087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P06AtanP5 * (q11EdgeS003G035082P06AtanDown ^ 2)) = N3.frac (5526141825632872638983658216486500700421076432514522661691914568142160950120285178319523363802095209739555020358618342126465087890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5526141825632872638983658216486500700421076432514522661691914568142160950120285178319523363802095209739555020358618342126465087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5526141825632872638983658216486500700421076432514522661691914568142160950120285178319523363802095209739555020358618342126465087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P06AtanP5 * (q11EdgeS003G035082P06AtanDown ^ 2)) = q11EdgeS003G035082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P06AtanDown ^ 2) 5 q11EdgeS003G035082P06AtanP5 q11EdgeS003G035082P06AtanP6 q11EdgeS003G035082P06AtanP5_exact hBridge19
def q11EdgeS003G035082P06AtanSeries : QI := ⟨((-32637970146116809311054636431514960619976497956757501351336512603607373665302325111045423220226012913885459120656805293770034839729889491596623233433602421705 : Rat) / (91 * 2 ^ 520)), ((-32637970145823809089750770503628460957955832043051534371132033049088891001653399126376297012544666347504789578640487437728020157970908364031603607974147984439 : Rat) / (91 * 2 ^ 520))⟩
def q11EdgeS003G035082P06AtanShifted : QI := ⟨((53492340720798963363967191489274269604195546416243557252064615965315516679882253682416231108564188632547649411821017920092908192397694840980247872709886257151855469613453987 : Rat) / (43392181396484375 * 2 ^ 520)), ((10698468144187735351399110583070464654257797332571237463938908802182042073824386801400054199630121730411225706574028531213013102095652011657439943567535870410728466043285369 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS003G035082P06AtanPositive : QI := ⟨((36092184337550642284909916947970744349640046735978109117652570645641426924528545830132483068450458777642666871199412063555126727115927979063981818005423612707422886950948999 : Rat) / (8678436279296875 * 2 ^ 520)), ((180460921687892924818322642529228147690721674582531454463022067339276625551489858261488325670520777368957757423050328249499617674299225028781457861019100085358533535384300893 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS003G035082P06AtanValue : QI := ⟨((1332213312259 : Rat) / 1099511627776), ((1332213312261 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2547d36bac267c89 : q11EdgeS003G035082P06AtanSeries.lo = N3.frac (-32637970146116809311054636431514960619976497956757501351336512603607373665302325111045423220226012913885459120656805293770034839729889491596623233433602421705) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e60d5007445aafa5 : q11EdgeS003G035082P06AtanSeries.hi = N3.frac (-32637970145823809089750770503628460957955832043051534371132033049088891001653399126376297012544666347504789578640487437728020157970908364031603607974147984439) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P06AtanSeries_exact : atser q11EdgeS003G035082P06AtanRatio = q11EdgeS003G035082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G035082P06AtanRatio q11EdgeS003G035082P06AtanDown q11EdgeS003G035082P06AtanUp q11EdgeS003G035082P06AtanH0 q11EdgeS003G035082P06AtanP6 q11EdgeS003G035082P06AtanSeries
    q11EdgeS003G035082P06AtanDown_exact q11EdgeS003G035082P06AtanUp_exact q11EdgeS003G035082P06AtanH0_exact q11EdgeS003G035082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P06AtanDown = N3.frac (-115310406255) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G035082P06AtanUp = N3.frac (-57655203127) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G035082P06AtanH0 = N3.frac (18009913758844692579309363517232236108958725231231461308099577146897042494481893637314701349822411762954528146279405420907) (((7 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8985bcb033c3b910
  have hBridge7 : q11EdgeS003G035082P06AtanP6 = N3.frac (5526141825632872638983658216486500700421076432514522661691914568142160950120285178319523363802095209739555020358618342126465087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b1f46b8729fc9404
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-115310406255 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115310406254 rfl
  have hBridge11 : q11EdgeS003G035082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt14 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt15 : (-115310406255 : Int) * (18009913758844692579309363517232236108958725231231461308099577146897042494481893637314701349822411762954528146279405420907 : Int) * (((7 * 2 ^ 440 : Nat) : Int) : Int) = (-2076730472149895600770746514497524838906111051440218617374275962802411782696705751060457839932019172490177399639310305824635440573285 : Int) * 1099511627776 * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanH0) = N3.frac (-2076730472149895600770746514497524838906111051440218617374275962802411782696705751060457839932019172490177399639310305824635440573285) (((7 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G035082P06AtanDown) = N3.frac (115310406255) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-115310406255) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (115310406255 : Int) * (5526141825632872638983658216486500700421076432514522661691914568142160950120285178319523363802095209739555020358618342126465087890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (637221658936473916483879579249127134488896372997655699307098594501225459751966875028479357277983760055257522140477076821097269871742249755859375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G035082P06AtanDown) * q11EdgeS003G035082P06AtanP6) = N3.frac (637221658936473916483879579249127134488896372997655699307098594501225459751966875028479357277983760055257522140477076821097269871742249755859375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (637221658936473916483879579249127134488896372997655699307098594501225459751966875028479357277983760055257522140477076821097269871742249755859375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (637221658936473916483879579249127134488896372997655699307098594501225459751966875028479357277983760055257522140477076821097269871742249755859375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G035082P06AtanDown) * q11EdgeS003G035082P06AtanP6) / (13 : Rat)) = N3.frac (637221658936473916483879579249127134488896372997655699307098594501225459751966875028479357277983760055257522140477076821097269871742249755859375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt33 : ((-2076730472149895600770746514497524838906111051440218617374275962802411782696705751060457839932019172490177399639310305824635440573285 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (637221658936473916483879579249127134488896372997655699307098594501225459751966875028479357277983760055257522140477076821097269871742249755859375 : Int) * ((7 * 2 ^ 440 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (-32637970146116809311054636431514960619976497956757501351336512603607373665302325111045423220226012913885459120656805293770034839729889491596623233433602421705 : Int) * ((7 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanH0) - (((-q11EdgeS003G035082P06AtanDown) * q11EdgeS003G035082P06AtanP6) / (13 : Rat))) = N3.frac (-32637970146116809311054636431514960619976497956757501351336512603607373665302325111045423220226012913885459120656805293770034839729889491596623233433602421705) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt38 : ((-2076730472149895600770746514497524838906111051440218617374275962802411782696705751060457839932019172490177399639310305824635440573285 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (637221658936473916483879579249127134488896372997655699307098594501225459751966875028479357277983760055257522140477076821097269871742249755859375 : Int) * ((7 * 2 ^ 440 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (-32637970146107888207829525796684186305867010176874656802114545423817074284979307954608895683975614202883567348016031688460068160654394129818418841937020390455 : Int) * ((7 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanH0) + (((-q11EdgeS003G035082P06AtanDown) * q11EdgeS003G035082P06AtanP6) / (13 : Rat))) = N3.frac (-32637970146107888207829525796684186305867010176874656802114545423817074284979307954608895683975614202883567348016031688460068160654394129818418841937020390455) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-57655203127 : Int) * 1099511627776 - (-115310406255 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G035082P06AtanUp - q11EdgeS003G035082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt48 : ((-32637970146107888207829525796684186305867010176874656802114545423817074284979307954608895683975614202883567348016031688460068160654394129818418841937020390455 : Int) * 1099511627776 + (1 : Int) * ((91 * 2 ^ 520 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (-32637970145823809089750770503628460957955832043051534371132033049088891001653399126376297012544666347504789578640487437728020157970908364031603607974147984439 : Int) * ((91 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanH0) + (((-q11EdgeS003G035082P06AtanDown) * q11EdgeS003G035082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G035082P06AtanUp - q11EdgeS003G035082P06AtanDown)) = N3.frac (-32637970145823809089750770503628460957955832043051534371132033049088891001653399126376297012544666347504789578640487437728020157970908364031603607974147984439) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G035082P06AtanSeries.lo = N3.frac (-32637970146116809311054636431514960619976497956757501351336512603607373665302325111045423220226012913885459120656805293770034839729889491596623233433602421705) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2547d36bac267c89
  have hBridge53 : q11EdgeS003G035082P06AtanSeries.hi = N3.frac (-32637970145823809089750770503628460957955832043051534371132033049088891001653399126376297012544666347504789578640487437728020157970908364031603607974147984439) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e60d5007445aafa5
  have hInt54 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt55 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt56 : (-32637970146116809311054636431514960619976497956757501351336512603607373665302325111045423220226012913885459120656805293770034839729889491596623233433602421705 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (-32637970146116809311054636431514960619976497956757501351336512603607373665302325111045423220226012913885459120656805293770034839729889491596623233433602421705 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanH0) - (((-q11EdgeS003G035082P06AtanDown) * q11EdgeS003G035082P06AtanP6) / (13 : Rat))) = q11EdgeS003G035082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt59 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt60 : (-32637970145823809089750770503628460957955832043051534371132033049088891001653399126376297012544666347504789578640487437728020157970908364031603607974147984439 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (-32637970145823809089750770503628460957955832043051534371132033049088891001653399126376297012544666347504789578640487437728020157970908364031603607974147984439 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G035082P06AtanDown * q11EdgeS003G035082P06AtanH0) + (((-q11EdgeS003G035082P06AtanDown) * q11EdgeS003G035082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G035082P06AtanUp - q11EdgeS003G035082P06AtanDown)) = q11EdgeS003G035082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b4cbf521074f5417 : q11EdgeS003G035082P06AtanShifted.lo = N3.frac (53492340720798963363967191489274269604195546416243557252064615965315516679882253682416231108564188632547649411821017920092908192397694840980247872709886257151855469613453987) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d6a285ad259fc98c : q11EdgeS003G035082P06AtanShifted.hi = N3.frac (10698468144187735351399110583070464654257797332571237463938908802182042073824386801400054199630121730411225706574028531213013102095652011657439943567535870410728466043285369) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P06AtanShifted_exact : atanS q11EdgeS003G035082P06AtanReduced = q11EdgeS003G035082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G035082P06AtanReduced q11EdgeS003G035082P06AtanRatio q11EdgeS003G035082P06AtanIndex q11EdgeS003G035082P06AtanSeries q11EdgeS003G035082P06AtanShifted
    q11EdgeS003G035082P06AtanIndex_exact q11EdgeS003G035082P06AtanRatio_exact q11EdgeS003G035082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G035082P06AtanSeries.lo = N3.frac (-32637970146116809311054636431514960619976497956757501351336512603607373665302325111045423220226012913885459120656805293770034839729889491596623233433602421705) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2547d36bac267c89
  have hBridge9 : q11EdgeS003G035082P06AtanSeries.hi = N3.frac (-32637970145823809089750770503628460957955832043051534371132033049088891001653399126376297012544666347504789578640487437728020157970908364031603607974147984439) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e60d5007445aafa5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt12 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((463647609000806116214 : Int) * ((91 * 2 ^ 520 : Nat) : Int) + (-32637970146116809311054636431514960619976497956757501351336512603607373665302325111045423220226012913885459120656805293770034839729889491596623233433602421705 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (53492340720798963363967191489274269604195546416243557252064615965315516679882253682416231108564188632547649411821017920092908192397694840980247872709886257151855469613453987 : Int) * 1000000000000000000000 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G035082P06AtanSeries.lo) = N3.frac (53492340720798963363967191489274269604195546416243557252064615965315516679882253682416231108564188632547649411821017920092908192397694840980247872709886257151855469613453987) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt17 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt18 : ((463647609000806116215 : Int) * ((91 * 2 ^ 520 : Nat) : Int) + (-32637970145823809089750770503628460957955832043051534371132033049088891001653399126376297012544666347504789578640487437728020157970908364031603607974147984439 : Int) * 1000000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (10698468144187735351399110583070464654257797332571237463938908802182042073824386801400054199630121730411225706574028531213013102095652011657439943567535870410728466043285369 : Int) * 1000000000000000000000 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G035082P06AtanSeries.hi) = N3.frac (10698468144187735351399110583070464654257797332571237463938908802182042073824386801400054199630121730411225706574028531213013102095652011657439943567535870410728466043285369) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G035082P06AtanShifted.lo = N3.frac (53492340720798963363967191489274269604195546416243557252064615965315516679882253682416231108564188632547649411821017920092908192397694840980247872709886257151855469613453987) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4cbf521074f5417
  have hBridge21 : q11EdgeS003G035082P06AtanShifted.hi = N3.frac (10698468144187735351399110583070464654257797332571237463938908802182042073824386801400054199630121730411225706574028531213013102095652011657439943567535870410728466043285369) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6a285ad259fc98c
  have hInt22 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (53492340720798963363967191489274269604195546416243557252064615965315516679882253682416231108564188632547649411821017920092908192397694840980247872709886257151855469613453987 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (53492340720798963363967191489274269604195546416243557252064615965315516679882253682416231108564188632547649411821017920092908192397694840980247872709886257151855469613453987 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G035082P06AtanSeries.lo) = q11EdgeS003G035082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt27 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt28 : (10698468144187735351399110583070464654257797332571237463938908802182042073824386801400054199630121730411225706574028531213013102095652011657439943567535870410728466043285369 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (10698468144187735351399110583070464654257797332571237463938908802182042073824386801400054199630121730411225706574028531213013102095652011657439943567535870410728466043285369 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G035082P06AtanSeries.hi) = q11EdgeS003G035082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G035082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0eee9f25582f0f59 : q11EdgeS003G035082P06AtanPositive.lo = N3.frac (36092184337550642284909916947970744349640046735978109117652570645641426924528545830132483068450458777642666871199412063555126727115927979063981818005423612707422886950948999) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_85dc1a272faa8f95 : q11EdgeS003G035082P06AtanPositive.hi = N3.frac (180460921687892924818322642529228147690721674582531454463022067339276625551489858261488325670520777368957757423050328249499617674299225028781457861019100085358533535384300893) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P06AtanPositive_exact : atanP q11EdgeS003G035082P06AtanMagnitude = q11EdgeS003G035082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G035082P06AtanMagnitude q11EdgeS003G035082P06AtanReduced q11EdgeS003G035082P06AtanShifted q11EdgeS003G035082P06AtanPositive
    q11EdgeS003G035082P06AtanReduced_exact q11EdgeS003G035082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P06AtanMagnitude = N3.frac (2250085997191313055883) (844769744650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (844769744650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844769744649999999999 rfl
  have hInt7 : (1 : Int) * 844769744650000000000 < (2250085997191313055883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1405316252541313055882 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G035082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G035082P06AtanShifted.lo = N3.frac (53492340720798963363967191489274269604195546416243557252064615965315516679882253682416231108564188632547649411821017920092908192397694840980247872709886257151855469613453987) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4cbf521074f5417
  have hBridge24 : q11EdgeS003G035082P06AtanShifted.hi = N3.frac (10698468144187735351399110583070464654257797332571237463938908802182042073824386801400054199630121730411225706574028531213013102095652011657439943567535870410728466043285369) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6a285ad259fc98c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) - (10698468144187735351399110583070464654257797332571237463938908802182042073824386801400054199630121730411225706574028531213013102095652011657439943567535870410728466043285369 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (36092184337550642284909916947970744349640046735978109117652570645641426924528545830132483068450458777642666871199412063555126727115927979063981818005423612707422886950948999 : Int) * 100000000000000000000 * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082P06AtanShifted.hi) = N3.frac (36092184337550642284909916947970744349640046735978109117652570645641426924528545830132483068450458777642666871199412063555126727115927979063981818005423612707422886950948999) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) - (53492340720798963363967191489274269604195546416243557252064615965315516679882253682416231108564188632547649411821017920092908192397694840980247872709886257151855469613453987 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (180460921687892924818322642529228147690721674582531454463022067339276625551489858261488325670520777368957757423050328249499617674299225028781457861019100085358533535384300893 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082P06AtanShifted.lo) = N3.frac (180460921687892924818322642529228147690721674582531454463022067339276625551489858261488325670520777368957757423050328249499617674299225028781457861019100085358533535384300893) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G035082P06AtanPositive.lo = N3.frac (36092184337550642284909916947970744349640046735978109117652570645641426924528545830132483068450458777642666871199412063555126727115927979063981818005423612707422886950948999) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0eee9f25582f0f59
  have hBridge46 : q11EdgeS003G035082P06AtanPositive.hi = N3.frac (180460921687892924818322642529228147690721674582531454463022067339276625551489858261488325670520777368957757423050328249499617674299225028781457861019100085358533535384300893) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85dc1a272faa8f95
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (36092184337550642284909916947970744349640046735978109117652570645641426924528545830132483068450458777642666871199412063555126727115927979063981818005423612707422886950948999 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (36092184337550642284909916947970744349640046735978109117652570645641426924528545830132483068450458777642666871199412063555126727115927979063981818005423612707422886950948999 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082P06AtanShifted.hi) = q11EdgeS003G035082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (180460921687892924818322642529228147690721674582531454463022067339276625551489858261488325670520777368957757423050328249499617674299225028781457861019100085358533535384300893 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (180460921687892924818322642529228147690721674582531454463022067339276625551489858261488325670520777368957757423050328249499617674299225028781457861019100085358533535384300893 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082P06AtanShifted.lo) = q11EdgeS003G035082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G035082P06AtanValue_exact : atanI q11EdgeS003G035082P06AtanArgument = q11EdgeS003G035082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G035082P06AtanArgument q11EdgeS003G035082P06AtanMagnitude q11EdgeS003G035082P06AtanPositive q11EdgeS003G035082P06AtanValue
    q11EdgeS003G035082P06AtanMagnitude_exact q11EdgeS003G035082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P06AtanArgument = N3.frac (2250085997191313055883) (844769744650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (844769744650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844769744649999999999 rfl
  have hInt7 : (0 : Int) * 844769744650000000000 ≤ (2250085997191313055883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2250085997191313055883 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G035082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082P06AtanPositive.lo = N3.frac (36092184337550642284909916947970744349640046735978109117652570645641426924528545830132483068450458777642666871199412063555126727115927979063981818005423612707422886950948999) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0eee9f25582f0f59
  have hBridge10 : q11EdgeS003G035082P06AtanPositive.hi = N3.frac (180460921687892924818322642529228147690721674582531454463022067339276625551489858261488325670520777368957757423050328249499617674299225028781457861019100085358533535384300893) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85dc1a272faa8f95
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1332213312259 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (36092184337550642284909916947970744349640046735978109117652570645641426924528545830132483068450458777642666871199412063555126727115927979063981818005423612707422886950948999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 90750448663111329953211241497765227463496897948548700381164280970034828186279819192978624736157528950508302307236657589477151254442368094704871825642469435163358447796224 rfl
  have hInt13 : (36092184337550642284909916947970744349640046735978109117652570645641426924528545830132483068450458777642666871199412063555126727115927979063981818005423612707422886950948999 : Int) * 1099511627776 < ((1332213312259 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29697104083191779687166814999633387057707945721043340883916787168704782719096258630244779215429570301122560523253559988594399883313114708690584729237679130564836641552203775 rfl
  have hBridge14 : (rdn q11EdgeS003G035082P06AtanPositive.lo) = N3.frac (1332213312259) 1099511627776 := root129_rdn_cert (1332213312259 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1332213312261 : Int)-1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) < (180460921687892924818322642529228147690721674582531454463022067339276625551489858261488325670520777368957757423050328249499617674299225028781457861019100085358533535384300893 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5130980593565133892157149809145565355152725489371322896940895584849210113150875640266883395119107184128216693830720409441661487152121155953479411207672062676768578200403967 rfl
  have hInt17 : (180460921687892924818322642529228147690721674582531454463022067339276625551489858261488325670520777368957757423050328249499617674299225028781457861019100085358533535384300893 : Int) * 1099511627776 ≤ (1332213312261 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 143808292065709321193442981396510196070704487605588125024548861663524877623261816606921905805709531966237127433973262821477723685685664227972968594108935937323231421799596032 rfl
  have hBridge18 : (rup q11EdgeS003G035082P06AtanPositive.hi) = N3.frac (1332213312261) 1099511627776 := root129_rup_cert (1332213312261 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G035082P06AtanValue.lo = N3.frac (1332213312259) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G035082P06AtanValue.hi = N3.frac (1332213312261) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1332213312259 : Int) * 1099511627776 = (1332213312259 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G035082P06AtanPositive.lo) = q11EdgeS003G035082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1332213312261 : Int) * 1099511627776 = (1332213312261 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G035082P06AtanPositive.hi) = q11EdgeS003G035082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G035082P06 : EV := ⟨⟨((-20063560637 : Rat) / 68719476736), ((-321016970189 : Rat) / 1099511627776)⟩, ⟨((699833563051 : Rat) / 2199023255552), ((699833563053 : Rat) / 2199023255552)⟩, ⟨((1332213312259 : Rat) / 1099511627776), ((1332213312261 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G035082P06AtU_exact : edge q11EdgeS003G035082P06U q11EdgeS003G035082Y = q11EdgeS003G035082P06 := by
  refine q11Edge082_exact q11EdgeS003G035082P06U q11EdgeS003G035082Y q11EdgeS003G035082P06LogArgument q11EdgeS003G035082P06AtanArgument q11EdgeS003G035082P06LogValue q11EdgeS003G035082P06AtanValue q11EdgeS003G035082P06
    q11EdgeS003G035082P06LogArgument_exact q11EdgeS003G035082P06AtanArgument_exact q11EdgeS003G035082P06LogValue_exact q11EdgeS003G035082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P06U = N3.frac (6750257991573939167649) (5244950450726883005000) := rfl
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
  have hInt18 : (0 : Int) * 5244950450726883005000 ≤ (6750257991573939167649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6750257991573939167649 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G035082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1048990090145376601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048990090145376600 rfl
  have hInt22 : (0 : Int) * 1048990090145376601 ≤ (506861846790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506861846790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G035082P06LogValue.lo = N3.frac (699833563051) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G035082P06LogValue.hi = N3.frac (699833563053) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (699833563051 : Int) * (2199023255552 : Int) = (699833563051 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P06LogValue.lo) = N3.frac (699833563051) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (699833563053 : Int) * (2199023255552 : Int) = (699833563053 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P06LogValue.hi) = N3.frac (699833563053) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G035082P06AtanValue.lo = N3.frac (1332213312259) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G035082P06AtanValue.hi = N3.frac (1332213312261) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((699833563051 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1499189692501 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1499189692501) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11533768015366360030460520693760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6750257991573939167649 : Int) * (-1499189692501 : Int) * (11533768015366360030460520693760000 : Int) = (-10119917202690151709752984197100149 : Int) * 5244950450726883005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10119917202690151709752984197100149) (11533768015366360030460520693760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (506861846790000000 : Int) * (1332213312259 : Int) * (9010756262004968773797281792 : Int) = (5275375779451716303114140625 : Int) * 1048990090145376601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G035082Y * q11EdgeS003G035082P06AtanValue.lo) = N3.frac (5275375779451716303114140625) (9010756262004968773797281792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11533768015366360030460520693760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11533768015366360030460520693760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10119917202690151709752984197100149 : Int) * 9010756262004968773797281792 + (5275375779451716303114140625 : Int) * 11533768015366360030460520693760000) * (11533768015366360030460520693760000 : Int) = (-3367436204991954841766884197100149 : Int) * 11533768015366360030460520693760000 * 9010756262004968773797281792 := rfl
  have hBridge57 : ((q11EdgeS003G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P06AtanValue.lo)) = N3.frac (-3367436204991954841766884197100149) (11533768015366360030460520693760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((699833563053 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1499189692499 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1499189692499) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11533768015366360030460520693760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6750257991573939167649 : Int) * (-1499189692499 : Int) * (11533768015366360030460520693760000 : Int) = (-10119917202676651193769836318764851 : Int) * 5244950450726883005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10119917202676651193769836318764851) (11533768015366360030460520693760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (506861846790000000 : Int) * (1332213312261 : Int) * (9010756262004968773797281792 : Int) = (5275375779459636019470234375 : Int) * 1048990090145376601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G035082Y * q11EdgeS003G035082P06AtanValue.hi) = N3.frac (5275375779459636019470234375) (9010756262004968773797281792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11533768015366360030460520693760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11533768015366360030460520693760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10119917202676651193769836318764851 : Int) * 9010756262004968773797281792 + (5275375779459636019470234375 : Int) * 11533768015366360030460520693760000) * (11533768015366360030460520693760000 : Int) = (-3367436204968317088847936318764851 : Int) * 11533768015366360030460520693760000 * 9010756262004968773797281792 := rfl
  have hBridge77 : ((q11EdgeS003G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P06AtanValue.hi)) = N3.frac (-3367436204968317088847936318764851) (11533768015366360030460520693760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11533768015366360030460520693760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-321016970192 : Int) * 11533768015366360030460520693760000 ≤ (-3367436204991954841766884197100149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7765510802493828096277434519781376 rfl
  have hInt80 : (-3367436204991954841766884197100149 : Int) * 1099511627776 < ((-321016970192 : Int)+1) * 11533768015366360030460520693760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3768257212872531934183086173978623 rfl
  have hBridge81 : (rdn ((q11EdgeS003G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P06AtanValue.lo))) = N3.frac (-321016970192) 1099511627776 := root129_rdn_cert (-321016970192 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11533768015366360030460520693760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-321016970189 : Int)-1) * 11533768015366360030460520693760000 < (-3367436204968317088847936318764851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10687958960640385137101502230298623 rfl
  have hInt84 : (-3367436204968317088847936318764851 : Int) * 1099511627776 ≤ (-321016970189 : Int) * 11533768015366360030460520693760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 845809054725974893359018463461376 rfl
  have hBridge85 : (rup ((q11EdgeS003G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P06AtanValue.hi))) = N3.frac (-321016970189) 1099511627776 := root129_rup_cert (-321016970189 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G035082P06.g.lo = N3.frac (-20063560637) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-321016970192 : Int) * 68719476736 = (-20063560637 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P06AtanValue.lo))) = q11EdgeS003G035082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G035082P06.g.hi = N3.frac (-321016970189) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-321016970189 : Int) * 1099511627776 = (-321016970189 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P06AtanValue.hi))) = q11EdgeS003G035082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G035082P06.l.lo = N3.frac (699833563051) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (699833563051 : Int) * 2199023255552 = (699833563051 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P06LogValue.lo) = q11EdgeS003G035082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G035082P06.l.hi = N3.frac (699833563053) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (699833563053 : Int) * 2199023255552 = (699833563053 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P06LogValue.hi) = q11EdgeS003G035082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G035082P06.a.lo = N3.frac (1332213312259) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1332213312259 : Int) * 1099511627776 = (1332213312259 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G035082P06AtanValue.lo = q11EdgeS003G035082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G035082P06.a.hi = N3.frac (1332213312261) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1332213312261 : Int) * 1099511627776 = (1332213312261 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G035082P06AtanValue.hi = q11EdgeS003G035082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G035082P06_exact : edge (q11EdgeS003G035082X - pinnedEdge 6) q11EdgeS003G035082Y = q11EdgeS003G035082P06 := by
  rw [q11EdgeS003G035082P06U_exact]
  exact q11EdgeS003G035082P06AtU_exact

end Li2Lean.P0.Q11Data
end
