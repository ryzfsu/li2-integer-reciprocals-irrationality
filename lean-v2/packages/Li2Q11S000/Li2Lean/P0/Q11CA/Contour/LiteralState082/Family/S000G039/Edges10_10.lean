/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G039.Coordinates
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
def q11EdgeS000G039082F01U : Rat := ((19538198395286125146301 : Rat) / 5004592084224422245000)
def q11EdgeS000G039082F01LogArgument : Rat := ((381861603277967779248559044373135768653982601 : Rat) / 25045941929481746637651382504050840025000000)
def q11EdgeS000G039082F01AtanArgument : Rat := ((19538198395286125146301 : Rat) / 346996749850000000000)
theorem q11EdgeS000G039082F01U_exact : q11EdgeS000G039082X + frequencyEdge 1 = q11EdgeS000G039082F01U := by
  have hBridge1 : q11EdgeS000G039082X = N3.frac (12031310268949491778801) (5004592084224422245000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031310268949491778801 : Int) * 2 + (3 : Int) * 5004592084224422245000) * (5004592084224422245000 : Int) = (19538198395286125146301 : Int) * 5004592084224422245000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G039082X + frequencyEdge 1) = N3.frac (19538198395286125146301) (5004592084224422245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G039082F01U = N3.frac (19538198395286125146301) (5004592084224422245000) := rfl
  have hInt9 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19538198395286125146301 : Int) * 5004592084224422245000 = (19538198395286125146301 : Int) * 5004592084224422245000 := rfl
  have hBridge12 : (q11EdgeS000G039082X + frequencyEdge 1) = q11EdgeS000G039082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G039082F01LogArgument_exact : q11EdgeS000G039082F01U ^ 2 + q11EdgeS000G039082Y ^ 2 = q11EdgeS000G039082F01LogArgument := by
  have hBridge1 : q11EdgeS000G039082F01U = N3.frac (19538198395286125146301) (5004592084224422245000) := rfl
  have hInt2 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19538198395286125146301 : Int) * (19538198395286125146301 : Int) * (25045941929481746637651382504050840025000000 : Int) = (381741196533561315773536544373135768653982601 : Int) * 5004592084224422245000 * 5004592084224422245000 := rfl
  have hBridge6 : (q11EdgeS000G039082F01U * q11EdgeS000G039082F01U) = N3.frac (381741196533561315773536544373135768653982601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F01U ^ 2) = (q11EdgeS000G039082F01U * q11EdgeS000G039082F01U) := pow_two q11EdgeS000G039082F01U
  have hBridge8 : (q11EdgeS000G039082F01U ^ 2) = N3.frac (381741196533561315773536544373135768653982601) (25045941929481746637651382504050840025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt10 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001837677179269865506055300162033601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69399349970000000 : Int) * (69399349970000000 : Int) * (1001837677179269865506055300162033601 : Int) = (4816269776258539000900000000000000 : Int) * 1000918416844884449 * 1000918416844884449 := rfl
  have hBridge14 : (q11EdgeS000G039082Y * q11EdgeS000G039082Y) = N3.frac (4816269776258539000900000000000000) (1001837677179269865506055300162033601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G039082Y ^ 2) = (q11EdgeS000G039082Y * q11EdgeS000G039082Y) := pow_two q11EdgeS000G039082Y
  have hBridge16 : (q11EdgeS000G039082Y ^ 2) = N3.frac (4816269776258539000900000000000000) (1001837677179269865506055300162033601) := hBridge15.trans hBridge14
  have hInt17 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001837677179269865506055300162033601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((381741196533561315773536544373135768653982601 : Int) * 1001837677179269865506055300162033601 + (4816269776258539000900000000000000 : Int) * 25045941929481746637651382504050840025000000) * (25045941929481746637651382504050840025000000 : Int) = (381861603277967779248559044373135768653982601 : Int) * 25045941929481746637651382504050840025000000 * 1001837677179269865506055300162033601 := rfl
  have hBridge21 : ((q11EdgeS000G039082F01U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = N3.frac (381861603277967779248559044373135768653982601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G039082F01LogArgument = N3.frac (381861603277967779248559044373135768653982601) (25045941929481746637651382504050840025000000) := rfl
  have hInt23 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381861603277967779248559044373135768653982601 : Int) * 25045941929481746637651382504050840025000000 = (381861603277967779248559044373135768653982601 : Int) * 25045941929481746637651382504050840025000000 := rfl
  have hBridge26 : ((q11EdgeS000G039082F01U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = q11EdgeS000G039082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G039082F01AtanArgument_exact : q11EdgeS000G039082F01U / q11EdgeS000G039082Y = q11EdgeS000G039082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G039082F01U = N3.frac (19538198395286125146301) (5004592084224422245000) := rfl
  have hBridge2 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69399349970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19538198395286125146301 : Int) * 1000918416844884449 * (346996749850000000000 : Int) = (19538198395286125146301 : Int) * 5004592084224422245000 * (69399349970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G039082F01U / q11EdgeS000G039082Y) = N3.frac (19538198395286125146301) (346996749850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G039082F01AtanArgument = N3.frac (19538198395286125146301) (346996749850000000000) := rfl
  have hInt10 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19538198395286125146301 : Int) * 346996749850000000000 = (19538198395286125146301 : Int) * 346996749850000000000 := rfl
  have hBridge13 : (q11EdgeS000G039082F01U / q11EdgeS000G039082Y) = q11EdgeS000G039082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G039082F01LogK : Int := 4
def q11EdgeS000G039082F01LogDown : Rat := ((523863898525 : Rat) / 549755813888)
def q11EdgeS000G039082F01LogUp : Rat := ((1047727797051 : Rat) / 1099511627776)
def q11EdgeS000G039082F01LogY : Rat := ((-25891915363 : Rat) / 1073619712413)
theorem q11EdgeS000G039082F01LogK_exact : logRed q11EdgeS000G039082F01LogArgument = q11EdgeS000G039082F01LogK := by
  have hBridge1 : q11EdgeS000G039082F01LogArgument = N3.frac (381861603277967779248559044373135768653982601) (25045941929481746637651382504050840025000000) := rfl
  have hInt2 : (25045941929481746637651382504050840025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2711426304175258896850706048270272347777401 : Int) * 381861603277967779248559044373135768653982601 + (-41339614960284446291955111965474364380766771 : Int) * 25045941929481746637651382504050840025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G039082F01LogArgument.num = (381861603277967779248559044373135768653982601 : Int) ∧ q11EdgeS000G039082F01LogArgument.den = (25045941929481746637651382504050840025000000 : Nat) := N3.canonical hInt2 (2711426304175258896850706048270272347777401) (-41339614960284446291955111965474364380766771) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 381861603277967779248559044373135768653982601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (381861603277967779248559044373135768653982601 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 381861603277967779248559044373135768653982601 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25045941929481746637651382504050840025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25045941929481746637651382504050840025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25045941929481746637651382504050840025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400735070871707946202422120064813440400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (381861603277967779248559044373135768653982601 : Int) * 1 * (400735070871707946202422120064813440400000000 : Int) = (381861603277967779248559044373135768653982601 : Int) * 25045941929481746637651382504050840025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G039082F01LogArgument / pow2z (4 : Int)) = N3.frac (381861603277967779248559044373135768653982601) (400735070871707946202422120064813440400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (400735070871707946202422120064813440400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400735070871707946202422120064813440399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (381861603277967779248559044373135768653982601 : Int) * 3 ≤ (4 : Int) * 400735070871707946202422120064813440400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 457355473652928447064011347139846455638052197 rfl
  have hBridge42 : (q11EdgeS000G039082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (400735070871707946202422120064813440400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400735070871707946202422120064813440399999999 rfl
  have hInt45 : (2 : Int) * 400735070871707946202422120064813440400000000 ≤ (381861603277967779248559044373135768653982601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344114668090487445340832892989780425161947803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G039082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G039082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G039082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 381861603277967779248559044373135768653982601 : Int) - (Nat.log2 25045941929481746637651382504050840025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G039082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G039082F01LogDown_exact : rdn (q11EdgeS000G039082F01LogArgument / pow2z q11EdgeS000G039082F01LogK) = q11EdgeS000G039082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G039082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G039082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F01LogArgument = N3.frac (381861603277967779248559044373135768653982601) (25045941929481746637651382504050840025000000) := rfl
  have hInt10 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400735070871707946202422120064813440400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381861603277967779248559044373135768653982601 : Int) * 1 * (400735070871707946202422120064813440400000000 : Int) = (381861603277967779248559044373135768653982601 : Int) * 25045941929481746637651382504050840025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F01LogArgument / pow2z q11EdgeS000G039082F01LogK) = N3.frac (381861603277967779248559044373135768653982601) (400735070871707946202422120064813440400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400735070871707946202422120064813440400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1047727797050 : Int) * 400735070871707946202422120064813440400000000 ≤ (381861603277967779248559044373135768653982601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 221300713219347751455933388665895310692325376 rfl
  have hInt18 : (381861603277967779248559044373135768653982601 : Int) * 1099511627776 < ((1047727797050 : Int)+1) * 400735070871707946202422120064813440400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179434357652360194746488731398918129707674623 rfl
  have hBridge19 : (rdn (q11EdgeS000G039082F01LogArgument / pow2z q11EdgeS000G039082F01LogK)) = N3.frac (1047727797050) 1099511627776 := root129_rdn_cert (1047727797050 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082F01LogDown = N3.frac (523863898525) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047727797050 : Int) * 549755813888 = (523863898525 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G039082F01LogArgument / pow2z q11EdgeS000G039082F01LogK)) = q11EdgeS000G039082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082F01LogUp_exact : rup (q11EdgeS000G039082F01LogArgument / pow2z q11EdgeS000G039082F01LogK) = q11EdgeS000G039082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G039082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G039082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F01LogArgument = N3.frac (381861603277967779248559044373135768653982601) (25045941929481746637651382504050840025000000) := rfl
  have hInt10 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400735070871707946202422120064813440400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381861603277967779248559044373135768653982601 : Int) * 1 * (400735070871707946202422120064813440400000000 : Int) = (381861603277967779248559044373135768653982601 : Int) * 25045941929481746637651382504050840025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F01LogArgument / pow2z q11EdgeS000G039082F01LogK) = N3.frac (381861603277967779248559044373135768653982601) (400735070871707946202422120064813440400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400735070871707946202422120064813440400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1047727797051 : Int)-1) * 400735070871707946202422120064813440400000000 < (381861603277967779248559044373135768653982601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221300713219347751455933388665895310692325375 rfl
  have hInt18 : (381861603277967779248559044373135768653982601 : Int) * 1099511627776 ≤ (1047727797051 : Int) * 400735070871707946202422120064813440400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179434357652360194746488731398918129707674624 rfl
  have hBridge19 : (rup (q11EdgeS000G039082F01LogArgument / pow2z q11EdgeS000G039082F01LogK)) = N3.frac (1047727797051) 1099511627776 := root129_rup_cert (1047727797051 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082F01LogUp = N3.frac (1047727797051) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047727797051 : Int) * 1099511627776 = (1047727797051 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G039082F01LogArgument / pow2z q11EdgeS000G039082F01LogK)) = q11EdgeS000G039082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082F01LogY_exact : logCoordinate q11EdgeS000G039082F01LogDown = q11EdgeS000G039082F01LogY := by
  have hBridge1 : q11EdgeS000G039082F01LogDown = N3.frac (523863898525) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((523863898525 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-25891915363 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G039082F01LogDown - (1 : Rat)) = N3.frac (-25891915363) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((523863898525 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1073619712413 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G039082F01LogDown + (1 : Rat)) = N3.frac (1073619712413) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25891915363 : Int) * 549755813888 * (1073619712413 : Int) = (-25891915363 : Int) * 549755813888 * (1073619712413 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G039082F01LogDown - (1 : Rat)) / (q11EdgeS000G039082F01LogDown + (1 : Rat))) = N3.frac (-25891915363) (1073619712413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G039082F01LogDown = ((q11EdgeS000G039082F01LogDown - (1 : Rat)) / (q11EdgeS000G039082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G039082F01LogDown = N3.frac (-25891915363) (1073619712413) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G039082F01LogY = N3.frac (-25891915363) (1073619712413) := rfl
  have hInt23 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25891915363 : Int) * 1073619712413 = (-25891915363 : Int) * 1073619712413 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G039082F01LogDown = q11EdgeS000G039082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G039082F01LogH0 : Rat := ((783519329535443024461458573164285492012651000764733511717304322875555335931054718118047254685220098864773948226655483793388 : Rat) / 783367406637514277144894072150006131623934926576224736429049988664647613189007145346681944488093479641530101933648503381865)
def q11EdgeS000G039082F01LogH1 : Rat := ((226618248472433118438593260704066384362380687734177724053289820493531271687536650647816476999337067 : Rat) / 679617485889274348691842901827317642844301110952316007116100595231887542713393029828953664864791585)
def q11EdgeS000G039082F01LogH2 : Rat := ((117970671104585214573246878922868070633937851004485196174130001494413761888 : Rat) / 589608302838392930882408487654323018148531454397741031955475846425130013465)
def q11EdgeS000G039082F01LogH3 : Rat := ((14621472051807178199647767999161508698635221933031 : Rat) / 102304004235879374350857770161119955771327159461597)
def q11EdgeS000G039082F01LogH4 : Rat := ((1409476186358887098656020 : Rat) / 12679252155699501089108259)
def q11EdgeS000G039082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082F01LogP1 : Rat := ((670391281164755421769 : Rat) / 1152659286881772826282569)
def q11EdgeS000G039082F01LogP2 : Rat := ((449424469861722157529974741180281079089361 : Rat) / 1328623431634797069491659352741817607419833239761)
def q11EdgeS000G039082F01LogP3 : Rat := ((301290246137390928137980825810035732293852856312779117995699609 : Rat) / 1531450137242579041253009058842397449736445336098028654429807393312026009)
def q11EdgeS000G039082F01LogP4 : Rat := ((201982354110490007889451576054835118012616442916067430771024491138626436009023388321 : Rat) / 1765240223089024282316475069681344526868314573902119499002858688913993617437384493062217311337121)
def q11EdgeS000G039082F01LogP5 : Rat := ((135407209144804699868078840535956572947280252268087331512827128120321273918326718367475566633611823759849 : Rat) / 2034720536720816304272452135454561380841389419678505808906623347180902891400018559342031024644398648419558706321164943849)
def q11EdgeS000G039082F01LogP6 : Rat := ((90775812417529609092597397037793441530743172969803194956629293514454859280707469767095471595083004299634386991948217362752881 : Rat) / 2345339522860314180979343340908090342395275918572815016420547553538614586514700461368860121299944191461738972753475466696202392050329304292468081)
theorem q11EdgeS000G039082F01LogH6_exact : hsum (q11EdgeS000G039082F01LogY ^ 2) 6 0 = q11EdgeS000G039082F01LogH6 := by
  have hBridge1 : q11EdgeS000G039082F01LogY = N3.frac (-25891915363) (1073619712413) := rfl
  have hInt2 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25891915363 : Int) * (-25891915363 : Int) * (1152659286881772826282569 : Int) = (670391281164755421769 : Int) * 1073619712413 * 1073619712413 := rfl
  have hBridge6 : (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) = N3.frac (670391281164755421769) (1152659286881772826282569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F01LogY ^ 2) = (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) := pow_two q11EdgeS000G039082F01LogY
  have hBridge8 : (q11EdgeS000G039082F01LogY ^ 2) = N3.frac (670391281164755421769) (1152659286881772826282569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G039082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G039082F01LogH5_exact : hsum (q11EdgeS000G039082F01LogY ^ 2) 5 1 = q11EdgeS000G039082F01LogH5 := by
  have hBridge1 : q11EdgeS000G039082F01LogY = N3.frac (-25891915363) (1073619712413) := rfl
  have hInt2 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25891915363 : Int) * (-25891915363 : Int) * (1152659286881772826282569 : Int) = (670391281164755421769 : Int) * 1073619712413 * 1073619712413 := rfl
  have hBridge6 : (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) = N3.frac (670391281164755421769) (1152659286881772826282569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F01LogY ^ 2) = (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) := pow_two q11EdgeS000G039082F01LogY
  have hBridge8 : (q11EdgeS000G039082F01LogY ^ 2) = N3.frac (670391281164755421769) (1152659286881772826282569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (670391281164755421769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1152659286881772826282569 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G039082F01LogY ^ 2) * q11EdgeS000G039082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082F01LogY ^ 2) * q11EdgeS000G039082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082F01LogY ^ 2) * q11EdgeS000G039082F01LogH6)) = q11EdgeS000G039082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F01LogY ^ 2) 5 0 q11EdgeS000G039082F01LogH6 q11EdgeS000G039082F01LogH5 q11EdgeS000G039082F01LogH6_exact hBridge32
theorem q11EdgeS000G039082F01LogH4_exact : hsum (q11EdgeS000G039082F01LogY ^ 2) 4 2 = q11EdgeS000G039082F01LogH4 := by
  have hBridge1 : q11EdgeS000G039082F01LogY = N3.frac (-25891915363) (1073619712413) := rfl
  have hInt2 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25891915363 : Int) * (-25891915363 : Int) * (1152659286881772826282569 : Int) = (670391281164755421769 : Int) * 1073619712413 * 1073619712413 := rfl
  have hBridge6 : (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) = N3.frac (670391281164755421769) (1152659286881772826282569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F01LogY ^ 2) = (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) := pow_two q11EdgeS000G039082F01LogY
  have hBridge8 : (q11EdgeS000G039082F01LogY ^ 2) = N3.frac (670391281164755421769) (1152659286881772826282569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F01LogH4 = N3.frac (1409476186358887098656020) (12679252155699501089108259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12679252155699501089108259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (670391281164755421769 : Int) * (1 : Int) * (12679252155699501089108259 : Int) = (670391281164755421769 : Int) * 1152659286881772826282569 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G039082F01LogY ^ 2) * q11EdgeS000G039082F01LogH5) = N3.frac (670391281164755421769) (12679252155699501089108259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12679252155699501089108259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12679252155699501089108259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12679252155699501089108259 + (670391281164755421769 : Int) * 9) * (12679252155699501089108259 : Int) = (1409476186358887098656020 : Int) * 9 * 12679252155699501089108259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082F01LogY ^ 2) * q11EdgeS000G039082F01LogH5)) = N3.frac (1409476186358887098656020) (12679252155699501089108259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12679252155699501089108259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12679252155699501089108259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1409476186358887098656020 : Int) * 12679252155699501089108259 = (1409476186358887098656020 : Int) * 12679252155699501089108259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082F01LogY ^ 2) * q11EdgeS000G039082F01LogH5)) = q11EdgeS000G039082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F01LogY ^ 2) 4 1 q11EdgeS000G039082F01LogH5 q11EdgeS000G039082F01LogH4 q11EdgeS000G039082F01LogH5_exact hBridge32
theorem q11EdgeS000G039082F01LogH3_exact : hsum (q11EdgeS000G039082F01LogY ^ 2) 3 3 = q11EdgeS000G039082F01LogH3 := by
  have hBridge1 : q11EdgeS000G039082F01LogY = N3.frac (-25891915363) (1073619712413) := rfl
  have hInt2 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25891915363 : Int) * (-25891915363 : Int) * (1152659286881772826282569 : Int) = (670391281164755421769 : Int) * 1073619712413 * 1073619712413 := rfl
  have hBridge6 : (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) = N3.frac (670391281164755421769) (1152659286881772826282569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F01LogY ^ 2) = (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) := pow_two q11EdgeS000G039082F01LogY
  have hBridge8 : (q11EdgeS000G039082F01LogY ^ 2) = N3.frac (670391281164755421769) (1152659286881772826282569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F01LogH3 = N3.frac (14621472051807178199647767999161508698635221933031) (102304004235879374350857770161119955771327159461597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F01LogH4 = N3.frac (1409476186358887098656020) (12679252155699501089108259) := rfl
  have hInt19 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12679252155699501089108259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14614857747982767764408252880159993681618165637371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (670391281164755421769 : Int) * (1409476186358887098656020 : Int) * (14614857747982767764408252880159993681618165637371 : Int) = (944900546344347891359302714502145288150899380 : Int) * 1152659286881772826282569 * 12679252155699501089108259 := rfl
  have hBridge23 : ((q11EdgeS000G039082F01LogY ^ 2) * q11EdgeS000G039082F01LogH4) = N3.frac (944900546344347891359302714502145288150899380) (14614857747982767764408252880159993681618165637371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14614857747982767764408252880159993681618165637371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (102304004235879374350857770161119955771327159461597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14614857747982767764408252880159993681618165637371 + (944900546344347891359302714502145288150899380 : Int) * 7) * (102304004235879374350857770161119955771327159461597 : Int) = (14621472051807178199647767999161508698635221933031 : Int) * 7 * 14614857747982767764408252880159993681618165637371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082F01LogY ^ 2) * q11EdgeS000G039082F01LogH4)) = N3.frac (14621472051807178199647767999161508698635221933031) (102304004235879374350857770161119955771327159461597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102304004235879374350857770161119955771327159461597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (102304004235879374350857770161119955771327159461597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14621472051807178199647767999161508698635221933031 : Int) * 102304004235879374350857770161119955771327159461597 = (14621472051807178199647767999161508698635221933031 : Int) * 102304004235879374350857770161119955771327159461597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082F01LogY ^ 2) * q11EdgeS000G039082F01LogH4)) = q11EdgeS000G039082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F01LogY ^ 2) 3 2 q11EdgeS000G039082F01LogH4 q11EdgeS000G039082F01LogH3 q11EdgeS000G039082F01LogH4_exact hBridge32
theorem q11EdgeS000G039082F01LogH2_exact : hsum (q11EdgeS000G039082F01LogY ^ 2) 2 4 = q11EdgeS000G039082F01LogH2 := by
  have hBridge1 : q11EdgeS000G039082F01LogY = N3.frac (-25891915363) (1073619712413) := rfl
  have hInt2 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25891915363 : Int) * (-25891915363 : Int) * (1152659286881772826282569 : Int) = (670391281164755421769 : Int) * 1073619712413 * 1073619712413 := rfl
  have hBridge6 : (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) = N3.frac (670391281164755421769) (1152659286881772826282569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F01LogY ^ 2) = (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) := pow_two q11EdgeS000G039082F01LogY
  have hBridge8 : (q11EdgeS000G039082F01LogY ^ 2) = N3.frac (670391281164755421769) (1152659286881772826282569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F01LogH2 = N3.frac (117970671104585214573246878922868070633937851004485196174130001494413761888) (589608302838392930882408487654323018148531454397741031955475846425130013465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F01LogH3 = N3.frac (14621472051807178199647767999161508698635221933031) (102304004235879374350857770161119955771327159461597) := rfl
  have hInt19 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102304004235879374350857770161119955771327159461597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117921660567678586176481697530864603629706290879548206391095169285026002693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (670391281164755421769 : Int) * (14621472051807178199647767999161508698635221933031 : Int) * (117921660567678586176481697530864603629706290879548206391095169285026002693 : Int) = (9802107381325679353036278400693400846312024987397956606966441877551839 : Int) * 1152659286881772826282569 * 102304004235879374350857770161119955771327159461597 := rfl
  have hBridge23 : ((q11EdgeS000G039082F01LogY ^ 2) * q11EdgeS000G039082F01LogH3) = N3.frac (9802107381325679353036278400693400846312024987397956606966441877551839) (117921660567678586176481697530864603629706290879548206391095169285026002693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117921660567678586176481697530864603629706290879548206391095169285026002693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (589608302838392930882408487654323018148531454397741031955475846425130013465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 117921660567678586176481697530864603629706290879548206391095169285026002693 + (9802107381325679353036278400693400846312024987397956606966441877551839 : Int) * 5) * (589608302838392930882408487654323018148531454397741031955475846425130013465 : Int) = (117970671104585214573246878922868070633937851004485196174130001494413761888 : Int) * 5 * 117921660567678586176481697530864603629706290879548206391095169285026002693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082F01LogY ^ 2) * q11EdgeS000G039082F01LogH3)) = N3.frac (117970671104585214573246878922868070633937851004485196174130001494413761888) (589608302838392930882408487654323018148531454397741031955475846425130013465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (589608302838392930882408487654323018148531454397741031955475846425130013465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (589608302838392930882408487654323018148531454397741031955475846425130013465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117970671104585214573246878922868070633937851004485196174130001494413761888 : Int) * 589608302838392930882408487654323018148531454397741031955475846425130013465 = (117970671104585214573246878922868070633937851004485196174130001494413761888 : Int) * 589608302838392930882408487654323018148531454397741031955475846425130013465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082F01LogY ^ 2) * q11EdgeS000G039082F01LogH3)) = q11EdgeS000G039082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F01LogY ^ 2) 2 3 q11EdgeS000G039082F01LogH3 q11EdgeS000G039082F01LogH2 q11EdgeS000G039082F01LogH3_exact hBridge32
theorem q11EdgeS000G039082F01LogH1_exact : hsum (q11EdgeS000G039082F01LogY ^ 2) 1 5 = q11EdgeS000G039082F01LogH1 := by
  have hBridge1 : q11EdgeS000G039082F01LogY = N3.frac (-25891915363) (1073619712413) := rfl
  have hInt2 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25891915363 : Int) * (-25891915363 : Int) * (1152659286881772826282569 : Int) = (670391281164755421769 : Int) * 1073619712413 * 1073619712413 := rfl
  have hBridge6 : (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) = N3.frac (670391281164755421769) (1152659286881772826282569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F01LogY ^ 2) = (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) := pow_two q11EdgeS000G039082F01LogY
  have hBridge8 : (q11EdgeS000G039082F01LogY ^ 2) = N3.frac (670391281164755421769) (1152659286881772826282569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F01LogH1 = N3.frac (226618248472433118438593260704066384362380687734177724053289820493531271687536650647816476999337067) (679617485889274348691842901827317642844301110952316007116100595231887542713393029828953664864791585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F01LogH2 = N3.frac (117970671104585214573246878922868070633937851004485196174130001494413761888) (589608302838392930882408487654323018148531454397741031955475846425130013465) := rfl
  have hInt19 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (589608302838392930882408487654323018148531454397741031955475846425130013465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (679617485889274348691842901827317642844301110952316007116100595231887542713393029828953664864791585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (670391281164755421769 : Int) * (117970671104585214573246878922868070633937851004485196174130001494413761888 : Int) * (679617485889274348691842901827317642844301110952316007116100595231887542713393029828953664864791585 : Int) = (79086509341668874645626761627170080946984083405721681256288749568757449738974038165255377739872 : Int) * 1152659286881772826282569 * 589608302838392930882408487654323018148531454397741031955475846425130013465 := rfl
  have hBridge23 : ((q11EdgeS000G039082F01LogY ^ 2) * q11EdgeS000G039082F01LogH2) = N3.frac (79086509341668874645626761627170080946984083405721681256288749568757449738974038165255377739872) (679617485889274348691842901827317642844301110952316007116100595231887542713393029828953664864791585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (679617485889274348691842901827317642844301110952316007116100595231887542713393029828953664864791585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (679617485889274348691842901827317642844301110952316007116100595231887542713393029828953664864791585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 679617485889274348691842901827317642844301110952316007116100595231887542713393029828953664864791585 + (79086509341668874645626761627170080946984083405721681256288749568757449738974038165255377739872 : Int) * 3) * (679617485889274348691842901827317642844301110952316007116100595231887542713393029828953664864791585 : Int) = (226618248472433118438593260704066384362380687734177724053289820493531271687536650647816476999337067 : Int) * 3 * 679617485889274348691842901827317642844301110952316007116100595231887542713393029828953664864791585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082F01LogY ^ 2) * q11EdgeS000G039082F01LogH2)) = N3.frac (226618248472433118438593260704066384362380687734177724053289820493531271687536650647816476999337067) (679617485889274348691842901827317642844301110952316007116100595231887542713393029828953664864791585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (679617485889274348691842901827317642844301110952316007116100595231887542713393029828953664864791585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (679617485889274348691842901827317642844301110952316007116100595231887542713393029828953664864791585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (226618248472433118438593260704066384362380687734177724053289820493531271687536650647816476999337067 : Int) * 679617485889274348691842901827317642844301110952316007116100595231887542713393029828953664864791585 = (226618248472433118438593260704066384362380687734177724053289820493531271687536650647816476999337067 : Int) * 679617485889274348691842901827317642844301110952316007116100595231887542713393029828953664864791585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082F01LogY ^ 2) * q11EdgeS000G039082F01LogH2)) = q11EdgeS000G039082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F01LogY ^ 2) 1 4 q11EdgeS000G039082F01LogH2 q11EdgeS000G039082F01LogH1 q11EdgeS000G039082F01LogH2_exact hBridge32
theorem q11EdgeS000G039082F01LogH0_exact : hsum (q11EdgeS000G039082F01LogY ^ 2) 0 6 = q11EdgeS000G039082F01LogH0 := by
  have hBridge1 : q11EdgeS000G039082F01LogY = N3.frac (-25891915363) (1073619712413) := rfl
  have hInt2 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25891915363 : Int) * (-25891915363 : Int) * (1152659286881772826282569 : Int) = (670391281164755421769 : Int) * 1073619712413 * 1073619712413 := rfl
  have hBridge6 : (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) = N3.frac (670391281164755421769) (1152659286881772826282569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F01LogY ^ 2) = (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) := pow_two q11EdgeS000G039082F01LogY
  have hBridge8 : (q11EdgeS000G039082F01LogY ^ 2) = N3.frac (670391281164755421769) (1152659286881772826282569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F01LogH0 = N3.frac (783519329535443024461458573164285492012651000764733511717304322875555335931054718118047254685220098864773948226655483793388) (783367406637514277144894072150006131623934926576224736429049988664647613189007145346681944488093479641530101933648503381865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F01LogH1 = N3.frac (226618248472433118438593260704066384362380687734177724053289820493531271687536650647816476999337067) (679617485889274348691842901827317642844301110952316007116100595231887542713393029828953664864791585) := rfl
  have hInt19 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (679617485889274348691842901827317642844301110952316007116100595231887542713393029828953664864791585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (783367406637514277144894072150006131623934926576224736429049988664647613189007145346681944488093479641530101933648503381865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (670391281164755421769 : Int) * (226618248472433118438593260704066384362380687734177724053289820493531271687536650647816476999337067 : Int) * (783367406637514277144894072150006131623934926576224736429049988664647613189007145346681944488093479641530101933648503381865 : Int) = (151922897928747316564501014279360388716074188508775288254334210907722742047572771365310197126619223243846293006980411523 : Int) * 1152659286881772826282569 * 679617485889274348691842901827317642844301110952316007116100595231887542713393029828953664864791585 := rfl
  have hBridge23 : ((q11EdgeS000G039082F01LogY ^ 2) * q11EdgeS000G039082F01LogH1) = N3.frac (151922897928747316564501014279360388716074188508775288254334210907722742047572771365310197126619223243846293006980411523) (783367406637514277144894072150006131623934926576224736429049988664647613189007145346681944488093479641530101933648503381865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (783367406637514277144894072150006131623934926576224736429049988664647613189007145346681944488093479641530101933648503381865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (783367406637514277144894072150006131623934926576224736429049988664647613189007145346681944488093479641530101933648503381865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 783367406637514277144894072150006131623934926576224736429049988664647613189007145346681944488093479641530101933648503381865 + (151922897928747316564501014279360388716074188508775288254334210907722742047572771365310197126619223243846293006980411523 : Int) * 1) * (783367406637514277144894072150006131623934926576224736429049988664647613189007145346681944488093479641530101933648503381865 : Int) = (783519329535443024461458573164285492012651000764733511717304322875555335931054718118047254685220098864773948226655483793388 : Int) * 1 * 783367406637514277144894072150006131623934926576224736429049988664647613189007145346681944488093479641530101933648503381865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082F01LogY ^ 2) * q11EdgeS000G039082F01LogH1)) = N3.frac (783519329535443024461458573164285492012651000764733511717304322875555335931054718118047254685220098864773948226655483793388) (783367406637514277144894072150006131623934926576224736429049988664647613189007145346681944488093479641530101933648503381865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (783367406637514277144894072150006131623934926576224736429049988664647613189007145346681944488093479641530101933648503381865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (783367406637514277144894072150006131623934926576224736429049988664647613189007145346681944488093479641530101933648503381865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (783519329535443024461458573164285492012651000764733511717304322875555335931054718118047254685220098864773948226655483793388 : Int) * 783367406637514277144894072150006131623934926576224736429049988664647613189007145346681944488093479641530101933648503381865 = (783519329535443024461458573164285492012651000764733511717304322875555335931054718118047254685220098864773948226655483793388 : Int) * 783367406637514277144894072150006131623934926576224736429049988664647613189007145346681944488093479641530101933648503381865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082F01LogY ^ 2) * q11EdgeS000G039082F01LogH1)) = q11EdgeS000G039082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F01LogY ^ 2) 0 5 q11EdgeS000G039082F01LogH1 q11EdgeS000G039082F01LogH0 q11EdgeS000G039082F01LogH1_exact hBridge32
theorem q11EdgeS000G039082F01LogP0_exact : (q11EdgeS000G039082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G039082F01LogP0 := by
  have hBridge1 : q11EdgeS000G039082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G039082F01LogP1_exact : (q11EdgeS000G039082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G039082F01LogP1 := by
  have hBridge1 : q11EdgeS000G039082F01LogP1 = N3.frac (670391281164755421769) (1152659286881772826282569) := rfl
  have hBridge2 : q11EdgeS000G039082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082F01LogY = N3.frac (-25891915363) (1073619712413) := rfl
  have hInt4 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25891915363 : Int) * (-25891915363 : Int) * (1152659286881772826282569 : Int) = (670391281164755421769 : Int) * 1073619712413 * 1073619712413 := rfl
  have hBridge8 : (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) = N3.frac (670391281164755421769) (1152659286881772826282569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F01LogY ^ 2) = (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) := pow_two q11EdgeS000G039082F01LogY
  have hBridge10 : (q11EdgeS000G039082F01LogY ^ 2) = N3.frac (670391281164755421769) (1152659286881772826282569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (670391281164755421769 : Int) * (1152659286881772826282569 : Int) = (670391281164755421769 : Int) * 1 * 1152659286881772826282569 := rfl
  have hBridge15 : (q11EdgeS000G039082F01LogP0 * (q11EdgeS000G039082F01LogY ^ 2)) = N3.frac (670391281164755421769) (1152659286881772826282569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (670391281164755421769 : Int) * 1152659286881772826282569 = (670391281164755421769 : Int) * 1152659286881772826282569 := rfl
  have hBridge19 : (q11EdgeS000G039082F01LogP0 * (q11EdgeS000G039082F01LogY ^ 2)) = q11EdgeS000G039082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F01LogY ^ 2) 0 q11EdgeS000G039082F01LogP0 q11EdgeS000G039082F01LogP1 q11EdgeS000G039082F01LogP0_exact hBridge19
theorem q11EdgeS000G039082F01LogP2_exact : (q11EdgeS000G039082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G039082F01LogP2 := by
  have hBridge1 : q11EdgeS000G039082F01LogP2 = N3.frac (449424469861722157529974741180281079089361) (1328623431634797069491659352741817607419833239761) := rfl
  have hBridge2 : q11EdgeS000G039082F01LogP1 = N3.frac (670391281164755421769) (1152659286881772826282569) := rfl
  have hBridge3 : q11EdgeS000G039082F01LogY = N3.frac (-25891915363) (1073619712413) := rfl
  have hInt4 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25891915363 : Int) * (-25891915363 : Int) * (1152659286881772826282569 : Int) = (670391281164755421769 : Int) * 1073619712413 * 1073619712413 := rfl
  have hBridge8 : (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) = N3.frac (670391281164755421769) (1152659286881772826282569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F01LogY ^ 2) = (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) := pow_two q11EdgeS000G039082F01LogY
  have hBridge10 : (q11EdgeS000G039082F01LogY ^ 2) = N3.frac (670391281164755421769) (1152659286881772826282569) := hBridge9.trans hBridge8
  have hInt11 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1328623431634797069491659352741817607419833239761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (670391281164755421769 : Int) * (670391281164755421769 : Int) * (1328623431634797069491659352741817607419833239761 : Int) = (449424469861722157529974741180281079089361 : Int) * 1152659286881772826282569 * 1152659286881772826282569 := rfl
  have hBridge15 : (q11EdgeS000G039082F01LogP1 * (q11EdgeS000G039082F01LogY ^ 2)) = N3.frac (449424469861722157529974741180281079089361) (1328623431634797069491659352741817607419833239761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1328623431634797069491659352741817607419833239761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1328623431634797069491659352741817607419833239761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (449424469861722157529974741180281079089361 : Int) * 1328623431634797069491659352741817607419833239761 = (449424469861722157529974741180281079089361 : Int) * 1328623431634797069491659352741817607419833239761 := rfl
  have hBridge19 : (q11EdgeS000G039082F01LogP1 * (q11EdgeS000G039082F01LogY ^ 2)) = q11EdgeS000G039082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F01LogY ^ 2) 1 q11EdgeS000G039082F01LogP1 q11EdgeS000G039082F01LogP2 q11EdgeS000G039082F01LogP1_exact hBridge19
theorem q11EdgeS000G039082F01LogP3_exact : (q11EdgeS000G039082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G039082F01LogP3 := by
  have hBridge1 : q11EdgeS000G039082F01LogP3 = N3.frac (301290246137390928137980825810035732293852856312779117995699609) (1531450137242579041253009058842397449736445336098028654429807393312026009) := rfl
  have hBridge2 : q11EdgeS000G039082F01LogP2 = N3.frac (449424469861722157529974741180281079089361) (1328623431634797069491659352741817607419833239761) := rfl
  have hBridge3 : q11EdgeS000G039082F01LogY = N3.frac (-25891915363) (1073619712413) := rfl
  have hInt4 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25891915363 : Int) * (-25891915363 : Int) * (1152659286881772826282569 : Int) = (670391281164755421769 : Int) * 1073619712413 * 1073619712413 := rfl
  have hBridge8 : (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) = N3.frac (670391281164755421769) (1152659286881772826282569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F01LogY ^ 2) = (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) := pow_two q11EdgeS000G039082F01LogY
  have hBridge10 : (q11EdgeS000G039082F01LogY ^ 2) = N3.frac (670391281164755421769) (1152659286881772826282569) := hBridge9.trans hBridge8
  have hInt11 : (1328623431634797069491659352741817607419833239761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1531450137242579041253009058842397449736445336098028654429807393312026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (449424469861722157529974741180281079089361 : Int) * (670391281164755421769 : Int) * (1531450137242579041253009058842397449736445336098028654429807393312026009 : Int) = (301290246137390928137980825810035732293852856312779117995699609 : Int) * 1328623431634797069491659352741817607419833239761 * 1152659286881772826282569 := rfl
  have hBridge15 : (q11EdgeS000G039082F01LogP2 * (q11EdgeS000G039082F01LogY ^ 2)) = N3.frac (301290246137390928137980825810035732293852856312779117995699609) (1531450137242579041253009058842397449736445336098028654429807393312026009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1531450137242579041253009058842397449736445336098028654429807393312026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1531450137242579041253009058842397449736445336098028654429807393312026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (301290246137390928137980825810035732293852856312779117995699609 : Int) * 1531450137242579041253009058842397449736445336098028654429807393312026009 = (301290246137390928137980825810035732293852856312779117995699609 : Int) * 1531450137242579041253009058842397449736445336098028654429807393312026009 := rfl
  have hBridge19 : (q11EdgeS000G039082F01LogP2 * (q11EdgeS000G039082F01LogY ^ 2)) = q11EdgeS000G039082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F01LogY ^ 2) 2 q11EdgeS000G039082F01LogP2 q11EdgeS000G039082F01LogP3 q11EdgeS000G039082F01LogP2_exact hBridge19
theorem q11EdgeS000G039082F01LogP4_exact : (q11EdgeS000G039082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G039082F01LogP4 := by
  have hBridge1 : q11EdgeS000G039082F01LogP4 = N3.frac (201982354110490007889451576054835118012616442916067430771024491138626436009023388321) (1765240223089024282316475069681344526868314573902119499002858688913993617437384493062217311337121) := rfl
  have hBridge2 : q11EdgeS000G039082F01LogP3 = N3.frac (301290246137390928137980825810035732293852856312779117995699609) (1531450137242579041253009058842397449736445336098028654429807393312026009) := rfl
  have hBridge3 : q11EdgeS000G039082F01LogY = N3.frac (-25891915363) (1073619712413) := rfl
  have hInt4 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25891915363 : Int) * (-25891915363 : Int) * (1152659286881772826282569 : Int) = (670391281164755421769 : Int) * 1073619712413 * 1073619712413 := rfl
  have hBridge8 : (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) = N3.frac (670391281164755421769) (1152659286881772826282569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F01LogY ^ 2) = (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) := pow_two q11EdgeS000G039082F01LogY
  have hBridge10 : (q11EdgeS000G039082F01LogY ^ 2) = N3.frac (670391281164755421769) (1152659286881772826282569) := hBridge9.trans hBridge8
  have hInt11 : (1531450137242579041253009058842397449736445336098028654429807393312026009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1765240223089024282316475069681344526868314573902119499002858688913993617437384493062217311337121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (301290246137390928137980825810035732293852856312779117995699609 : Int) * (670391281164755421769 : Int) * (1765240223089024282316475069681344526868314573902119499002858688913993617437384493062217311337121 : Int) = (201982354110490007889451576054835118012616442916067430771024491138626436009023388321 : Int) * 1531450137242579041253009058842397449736445336098028654429807393312026009 * 1152659286881772826282569 := rfl
  have hBridge15 : (q11EdgeS000G039082F01LogP3 * (q11EdgeS000G039082F01LogY ^ 2)) = N3.frac (201982354110490007889451576054835118012616442916067430771024491138626436009023388321) (1765240223089024282316475069681344526868314573902119499002858688913993617437384493062217311337121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1765240223089024282316475069681344526868314573902119499002858688913993617437384493062217311337121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1765240223089024282316475069681344526868314573902119499002858688913993617437384493062217311337121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (201982354110490007889451576054835118012616442916067430771024491138626436009023388321 : Int) * 1765240223089024282316475069681344526868314573902119499002858688913993617437384493062217311337121 = (201982354110490007889451576054835118012616442916067430771024491138626436009023388321 : Int) * 1765240223089024282316475069681344526868314573902119499002858688913993617437384493062217311337121 := rfl
  have hBridge19 : (q11EdgeS000G039082F01LogP3 * (q11EdgeS000G039082F01LogY ^ 2)) = q11EdgeS000G039082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F01LogY ^ 2) 3 q11EdgeS000G039082F01LogP3 q11EdgeS000G039082F01LogP4 q11EdgeS000G039082F01LogP3_exact hBridge19
theorem q11EdgeS000G039082F01LogP5_exact : (q11EdgeS000G039082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G039082F01LogP5 := by
  have hBridge1 : q11EdgeS000G039082F01LogP5 = N3.frac (135407209144804699868078840535956572947280252268087331512827128120321273918326718367475566633611823759849) (2034720536720816304272452135454561380841389419678505808906623347180902891400018559342031024644398648419558706321164943849) := rfl
  have hBridge2 : q11EdgeS000G039082F01LogP4 = N3.frac (201982354110490007889451576054835118012616442916067430771024491138626436009023388321) (1765240223089024282316475069681344526868314573902119499002858688913993617437384493062217311337121) := rfl
  have hBridge3 : q11EdgeS000G039082F01LogY = N3.frac (-25891915363) (1073619712413) := rfl
  have hInt4 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25891915363 : Int) * (-25891915363 : Int) * (1152659286881772826282569 : Int) = (670391281164755421769 : Int) * 1073619712413 * 1073619712413 := rfl
  have hBridge8 : (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) = N3.frac (670391281164755421769) (1152659286881772826282569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F01LogY ^ 2) = (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) := pow_two q11EdgeS000G039082F01LogY
  have hBridge10 : (q11EdgeS000G039082F01LogY ^ 2) = N3.frac (670391281164755421769) (1152659286881772826282569) := hBridge9.trans hBridge8
  have hInt11 : (1765240223089024282316475069681344526868314573902119499002858688913993617437384493062217311337121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2034720536720816304272452135454561380841389419678505808906623347180902891400018559342031024644398648419558706321164943849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (201982354110490007889451576054835118012616442916067430771024491138626436009023388321 : Int) * (670391281164755421769 : Int) * (2034720536720816304272452135454561380841389419678505808906623347180902891400018559342031024644398648419558706321164943849 : Int) = (135407209144804699868078840535956572947280252268087331512827128120321273918326718367475566633611823759849 : Int) * 1765240223089024282316475069681344526868314573902119499002858688913993617437384493062217311337121 * 1152659286881772826282569 := rfl
  have hBridge15 : (q11EdgeS000G039082F01LogP4 * (q11EdgeS000G039082F01LogY ^ 2)) = N3.frac (135407209144804699868078840535956572947280252268087331512827128120321273918326718367475566633611823759849) (2034720536720816304272452135454561380841389419678505808906623347180902891400018559342031024644398648419558706321164943849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2034720536720816304272452135454561380841389419678505808906623347180902891400018559342031024644398648419558706321164943849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2034720536720816304272452135454561380841389419678505808906623347180902891400018559342031024644398648419558706321164943849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (135407209144804699868078840535956572947280252268087331512827128120321273918326718367475566633611823759849 : Int) * 2034720536720816304272452135454561380841389419678505808906623347180902891400018559342031024644398648419558706321164943849 = (135407209144804699868078840535956572947280252268087331512827128120321273918326718367475566633611823759849 : Int) * 2034720536720816304272452135454561380841389419678505808906623347180902891400018559342031024644398648419558706321164943849 := rfl
  have hBridge19 : (q11EdgeS000G039082F01LogP4 * (q11EdgeS000G039082F01LogY ^ 2)) = q11EdgeS000G039082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F01LogY ^ 2) 4 q11EdgeS000G039082F01LogP4 q11EdgeS000G039082F01LogP5 q11EdgeS000G039082F01LogP4_exact hBridge19
theorem q11EdgeS000G039082F01LogP6_exact : (q11EdgeS000G039082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G039082F01LogP6 := by
  have hBridge1 : q11EdgeS000G039082F01LogP6 = N3.frac (90775812417529609092597397037793441530743172969803194956629293514454859280707469767095471595083004299634386991948217362752881) (2345339522860314180979343340908090342395275918572815016420547553538614586514700461368860121299944191461738972753475466696202392050329304292468081) := rfl
  have hBridge2 : q11EdgeS000G039082F01LogP5 = N3.frac (135407209144804699868078840535956572947280252268087331512827128120321273918326718367475566633611823759849) (2034720536720816304272452135454561380841389419678505808906623347180902891400018559342031024644398648419558706321164943849) := rfl
  have hBridge3 : q11EdgeS000G039082F01LogY = N3.frac (-25891915363) (1073619712413) := rfl
  have hInt4 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25891915363 : Int) * (-25891915363 : Int) * (1152659286881772826282569 : Int) = (670391281164755421769 : Int) * 1073619712413 * 1073619712413 := rfl
  have hBridge8 : (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) = N3.frac (670391281164755421769) (1152659286881772826282569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F01LogY ^ 2) = (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) := pow_two q11EdgeS000G039082F01LogY
  have hBridge10 : (q11EdgeS000G039082F01LogY ^ 2) = N3.frac (670391281164755421769) (1152659286881772826282569) := hBridge9.trans hBridge8
  have hInt11 : (2034720536720816304272452135454561380841389419678505808906623347180902891400018559342031024644398648419558706321164943849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2345339522860314180979343340908090342395275918572815016420547553538614586514700461368860121299944191461738972753475466696202392050329304292468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (135407209144804699868078840535956572947280252268087331512827128120321273918326718367475566633611823759849 : Int) * (670391281164755421769 : Int) * (2345339522860314180979343340908090342395275918572815016420547553538614586514700461368860121299944191461738972753475466696202392050329304292468081 : Int) = (90775812417529609092597397037793441530743172969803194956629293514454859280707469767095471595083004299634386991948217362752881 : Int) * 2034720536720816304272452135454561380841389419678505808906623347180902891400018559342031024644398648419558706321164943849 * 1152659286881772826282569 := rfl
  have hBridge15 : (q11EdgeS000G039082F01LogP5 * (q11EdgeS000G039082F01LogY ^ 2)) = N3.frac (90775812417529609092597397037793441530743172969803194956629293514454859280707469767095471595083004299634386991948217362752881) (2345339522860314180979343340908090342395275918572815016420547553538614586514700461368860121299944191461738972753475466696202392050329304292468081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2345339522860314180979343340908090342395275918572815016420547553538614586514700461368860121299944191461738972753475466696202392050329304292468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2345339522860314180979343340908090342395275918572815016420547553538614586514700461368860121299944191461738972753475466696202392050329304292468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90775812417529609092597397037793441530743172969803194956629293514454859280707469767095471595083004299634386991948217362752881 : Int) * 2345339522860314180979343340908090342395275918572815016420547553538614586514700461368860121299944191461738972753475466696202392050329304292468081 = (90775812417529609092597397037793441530743172969803194956629293514454859280707469767095471595083004299634386991948217362752881 : Int) * 2345339522860314180979343340908090342395275918572815016420547553538614586514700461368860121299944191461738972753475466696202392050329304292468081 := rfl
  have hBridge19 : (q11EdgeS000G039082F01LogP5 * (q11EdgeS000G039082F01LogY ^ 2)) = q11EdgeS000G039082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F01LogY ^ 2) 5 q11EdgeS000G039082F01LogP5 q11EdgeS000G039082F01LogP6 q11EdgeS000G039082F01LogP5_exact hBridge19
def q11EdgeS000G039082F01LogPositive : QI := ⟨((748862645099 : Rat) / 274877906944), ((1497725290199 : Rat) / 549755813888)⟩
theorem q11EdgeS000G039082F01LogPositive_exact : logPos q11EdgeS000G039082F01LogArgument q11EdgeS000G039082F01LogK = q11EdgeS000G039082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G039082F01LogArgument q11EdgeS000G039082F01LogK q11EdgeS000G039082F01LogDown q11EdgeS000G039082F01LogUp q11EdgeS000G039082F01LogY q11EdgeS000G039082F01LogH0 q11EdgeS000G039082F01LogP6 q11EdgeS000G039082F01LogPositive
    q11EdgeS000G039082F01LogDown_exact q11EdgeS000G039082F01LogUp_exact q11EdgeS000G039082F01LogY_exact q11EdgeS000G039082F01LogH0_exact q11EdgeS000G039082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F01LogDown = N3.frac (523863898525) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G039082F01LogUp = N3.frac (1047727797051) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G039082F01LogY = N3.frac (-25891915363) (1073619712413) := rfl
  have hBridge7 : q11EdgeS000G039082F01LogH0 = N3.frac (783519329535443024461458573164285492012651000764733511717304322875555335931054718118047254685220098864773948226655483793388) (783367406637514277144894072150006131623934926576224736429049988664647613189007145346681944488093479641530101933648503381865) := rfl
  have hBridge8 : q11EdgeS000G039082F01LogP6 = N3.frac (90775812417529609092597397037793441530743172969803194956629293514454859280707469767095471595083004299634386991948217362752881) (2345339522860314180979343340908090342395275918572815016420547553538614586514700461368860121299944191461738972753475466696202392050329304292468081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (523863898525 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523863898524 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G039082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1073619712413 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073619712412 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25891915363 : Int) * 1 < (0 : Int) * 1073619712413 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25891915362 rfl
  have hBridge16 : q11EdgeS000G039082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G039082F01LogY) = N3.frac (25891915363) (1073619712413) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25891915363) (1073619712413))
  have hInt18 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (783367406637514277144894072150006131623934926576224736429049988664647613189007145346681944488093479641530101933648503381865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (841038689827885705565482752473038055630275640538192672248213373408939880371968717200106760425086552115400018369286281408665759219590245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25891915363 : Int) * (783519329535443024461458573164285492012651000764733511717304322875555335931054718118047254685220098864773948226655483793388 : Int) * (841038689827885705565482752473038055630275640538192672248213373408939880371968717200106760425086552115400018369286281408665759219590245 : Int) = (-20286816165606196898064824031900423053560372237057728360634212310407903539549901564834302161144224006833219449611907726938220275019844 : Int) * 1073619712413 * 783367406637514277144894072150006131623934926576224736429049988664647613189007145346681944488093479641530101933648503381865 := rfl
  have hBridge22 : (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogH0) = N3.frac (-20286816165606196898064824031900423053560372237057728360634212310407903539549901564834302161144224006833219449611907726938220275019844) (841038689827885705565482752473038055630275640538192672248213373408939880371968717200106760425086552115400018369286281408665759219590245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (841038689827885705565482752473038055630275640538192672248213373408939880371968717200106760425086552115400018369286281408665759219590245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (841038689827885705565482752473038055630275640538192672248213373408939880371968717200106760425086552115400018369286281408665759219590245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-20286816165606196898064824031900423053560372237057728360634212310407903539549901564834302161144224006833219449611907726938220275019844 : Int) * (841038689827885705565482752473038055630275640538192672248213373408939880371968717200106760425086552115400018369286281408665759219590245 : Int) = (-40573632331212393796129648063800846107120744474115456721268424620815807079099803129668604322288448013666438899223815453876440550039688 : Int) * 1 * 841038689827885705565482752473038055630275640538192672248213373408939880371968717200106760425086552115400018369286281408665759219590245 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogH0)) = N3.frac (-40573632331212393796129648063800846107120744474115456721268424620815807079099803129668604322288448013666438899223815453876440550039688) (841038689827885705565482752473038055630275640538192672248213373408939880371968717200106760425086552115400018369286281408665759219590245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2345339522860314180979343340908090342395275918572815016420547553538614586514700461368860121299944191461738972753475466696202392050329304292468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2518002744044133150153868232359330571667438833267930063329276137094118112864359617331674019743670378550102006020460373300627771392317225096425947565201989453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25891915363 : Int) * (90775812417529609092597397037793441530743172969803194956629293514454859280707469767095471595083004299634386991948217362752881 : Int) * (2518002744044133150153868232359330571667438833267930063329276137094118112864359617331674019743670378550102006020460373300627771392317225096425947565201989453 : Int) = (2350359652122241056172007033936654700390491397024213678584034123442750033580152865971517272880459754285898639839911406435124663536410803 : Int) * 1073619712413 * 2345339522860314180979343340908090342395275918572815016420547553538614586514700461368860121299944191461738972753475466696202392050329304292468081 := rfl
  have hBridge32 : ((-q11EdgeS000G039082F01LogY) * q11EdgeS000G039082F01LogP6) = N3.frac (2350359652122241056172007033936654700390491397024213678584034123442750033580152865971517272880459754285898639839911406435124663536410803) (2518002744044133150153868232359330571667438833267930063329276137094118112864359617331674019743670378550102006020460373300627771392317225096425947565201989453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1073619712413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25891915363 : Int) * (-25891915363 : Int) * (1152659286881772826282569 : Int) = (670391281164755421769 : Int) * 1073619712413 * 1073619712413 := rfl
  have hBridge37 : (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) = N3.frac (670391281164755421769) (1152659286881772826282569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G039082F01LogY ^ 2) = (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogY) := pow_two q11EdgeS000G039082F01LogY
  have hBridge39 : (q11EdgeS000G039082F01LogY ^ 2) = N3.frac (670391281164755421769) (1152659286881772826282569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1152659286881772826282569 - (670391281164755421769 : Int) * 1) * (1152659286881772826282569 : Int) = (1151988895600608070860800 : Int) * 1 * 1152659286881772826282569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G039082F01LogY ^ 2)) = N3.frac (1151988895600608070860800) (1152659286881772826282569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2518002744044133150153868232359330571667438833267930063329276137094118112864359617331674019743670378550102006020460373300627771392317225096425947565201989453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1152659286881772826282569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2516538263512229660149342847187248043974951767912866041866273826753260476191509625009280371912331907505182058875618523715080072608646967913952113705195929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1151988895600608070860800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2350359652122241056172007033936654700390491397024213678584034123442750033580152865971517272880459754285898639839911406435124663536410803 : Int) * 1152659286881772826282569 * (2516538263512229660149342847187248043974951767912866041866273826753260476191509625009280371912331907505182058875618523715080072608646967913952113705195929600 : Int) = (2350359652122241056172007033936654700390491397024213678584034123442750033580152865971517272880459754285898639839911406435124663536410803 : Int) * 2518002744044133150153868232359330571667438833267930063329276137094118112864359617331674019743670378550102006020460373300627771392317225096425947565201989453 * (1151988895600608070860800 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G039082F01LogY) * q11EdgeS000G039082F01LogP6) / ((1 : Rat) - (q11EdgeS000G039082F01LogY ^ 2))) = N3.frac (2350359652122241056172007033936654700390491397024213678584034123442750033580152865971517272880459754285898639839911406435124663536410803) (2516538263512229660149342847187248043974951767912866041866273826753260476191509625009280371912331907505182058875618523715080072608646967913952113705195929600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2516538263512229660149342847187248043974951767912866041866273826753260476191509625009280371912331907505182058875618523715080072608646967913952113705195929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1258269131756114830074671423593624021987475883956433020933136913376630238095754812504640185956165953752591029437809261857540036304323483956976056852597964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2350359652122241056172007033936654700390491397024213678584034123442750033580152865971517272880459754285898639839911406435124663536410803 : Int) * (1258269131756114830074671423593624021987475883956433020933136913376630238095754812504640185956165953752591029437809261857540036304323483956976056852597964800 : Int) = (2350359652122241056172007033936654700390491397024213678584034123442750033580152865971517272880459754285898639839911406435124663536410803 : Int) * 1 * 2516538263512229660149342847187248043974951767912866041866273826753260476191509625009280371912331907505182058875618523715080072608646967913952113705195929600 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G039082F01LogY) * q11EdgeS000G039082F01LogP6) / ((1 : Rat) - (q11EdgeS000G039082F01LogY ^ 2)))) = N3.frac (2350359652122241056172007033936654700390491397024213678584034123442750033580152865971517272880459754285898639839911406435124663536410803) (1258269131756114830074671423593624021987475883956433020933136913376630238095754812504640185956165953752591029437809261857540036304323483956976056852597964800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G039082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G039082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G039082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G039082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1047727797051 : Int) * 549755813888 - (523863898525 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G039082F01LogUp - q11EdgeS000G039082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1047727797050 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (523863898525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1047727797050 : Int) = (1 : Int) * 1099511627776 * (523863898525 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G039082F01LogUp - q11EdgeS000G039082F01LogDown) / q11EdgeS000G039082F01LogDown) = N3.frac (1) (1047727797050) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (841038689827885705565482752473038055630275640538192672248213373408939880371968717200106760425086552115400018369286281408665759219590245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1258269131756114830074671423593624021987475883956433020933136913376630238095754812504640185956165953752591029437809261857540036304323483956976056852597964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8807883922292803810522699965155368153912331187695031146531958393636411666670283687532481301693161676268137206064664833002780254130264387698832397968185753600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-40573632331212393796129648063800846107120744474115456721268424620815807079099803129668604322288448013666438899223815453876440550039688 : Int) * 1258269131756114830074671423593624021987475883956433020933136913376630238095754812504640185956165953752591029437809261857540036304323483956976056852597964800 - (2350359652122241056172007033936654700390491397024213678584034123442750033580152865971517272880459754285898639839911406435124663536410803 : Int) * 841038689827885705565482752473038055630275640538192672248213373408939880371968717200106760425086552115400018369286281408665759219590245) * (8807883922292803810522699965155368153912331187695031146531958393636411666670283687532481301693161676268137206064664833002780254130264387698832397968185753600 : Int) = (-424912489997622641668935316277927107212241705204812883042056364680738015792832633690764650582375832008624286287538573403590882460826431710415649540721452261 : Int) * 841038689827885705565482752473038055630275640538192672248213373408939880371968717200106760425086552115400018369286281408665759219590245 * 1258269131756114830074671423593624021987475883956433020933136913376630238095754812504640185956165953752591029437809261857540036304323483956976056852597964800 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082F01LogY) * q11EdgeS000G039082F01LogP6) / ((1 : Rat) - (q11EdgeS000G039082F01LogY ^ 2))))) = N3.frac (-424912489997622641668935316277927107212241705204812883042056364680738015792832633690764650582375832008624286287538573403590882460826431710415649540721452261) (8807883922292803810522699965155368153912331187695031146531958393636411666670283687532481301693161676268137206064664833002780254130264387698832397968185753600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G039082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8807883922292803810522699965155368153912331187695031146531958393636411666670283687532481301693161676268137206064664833002780254130264387698832397968185753600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (167997053571563793383077620795352328375097869638348219805373351929405434926419900656365991624701722646105522271436020526939015467267310861565254172672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-424912489997622641668935316277927107212241705204812883042056364680738015792832633690764650582375832008624286287538573403590882460826431710415649540721452261 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 8807883922292803810522699965155368153912331187695031146531958393636411666670283687532481301693161676268137206064664833002780254130264387698832397968185753600) * (167997053571563793383077620795352328375097869638348219805373351929405434926419900656365991624701722646105522271436020526939015467267310861565254172672000000000000000000000 : Int) = (457682173533410928597800719567845900988331271598560080296016919527779685770195753775156408352683507606622352407522976455554121667557520117225436275722051807303215173468271 : Int) * 8807883922292803810522699965155368153912331187695031146531958393636411666670283687532481301693161676268137206064664833002780254130264387698832397968185753600 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082F01LogY) * q11EdgeS000G039082F01LogP6) / ((1 : Rat) - (q11EdgeS000G039082F01LogY ^ 2))))) + ((q11EdgeS000G039082F01LogK : Rat) * L2.lo)) = N3.frac (457682173533410928597800719567845900988331271598560080296016919527779685770195753775156408352683507606622352407522976455554121667557520117225436275722051807303215173468271) (167997053571563793383077620795352328375097869638348219805373351929405434926419900656365991624701722646105522271436020526939015467267310861565254172672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (841038689827885705565482752473038055630275640538192672248213373408939880371968717200106760425086552115400018369286281408665759219590245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1258269131756114830074671423593624021987475883956433020933136913376630238095754812504640185956165953752591029437809261857540036304323483956976056852597964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2935961307430934603507566655051789384637443729231677048843986131212137222223427895844160433897720558756045735354888277667593418043421462566277465989395251200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-40573632331212393796129648063800846107120744474115456721268424620815807079099803129668604322288448013666438899223815453876440550039688 : Int) * 1258269131756114830074671423593624021987475883956433020933136913376630238095754812504640185956165953752591029437809261857540036304323483956976056852597964800 + (2350359652122241056172007033936654700390491397024213678584034123442750033580152865971517272880459754285898639839911406435124663536410803 : Int) * 841038689827885705565482752473038055630275640538192672248213373408939880371968717200106760425086552115400018369286281408665759219590245) * (2935961307430934603507566655051789384637443729231677048843986131212137222223427895844160433897720558756045735354888277667593418043421462566277465989395251200 : Int) = (-141637496665874213878676760382738577475277868909899905745529828374133008097552051987522050037417897295007681489070712281196100501022557340107968083737233673 : Int) * 841038689827885705565482752473038055630275640538192672248213373408939880371968717200106760425086552115400018369286281408665759219590245 * 1258269131756114830074671423593624021987475883956433020933136913376630238095754812504640185956165953752591029437809261857540036304323483956976056852597964800 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082F01LogY) * q11EdgeS000G039082F01LogP6) / ((1 : Rat) - (q11EdgeS000G039082F01LogY ^ 2))))) = N3.frac (-141637496665874213878676760382738577475277868909899905745529828374133008097552051987522050037417897295007681489070712281196100501022557340107968083737233673) (2935961307430934603507566655051789384637443729231677048843986131212137222223427895844160433897720558756045735354888277667593418043421462566277465989395251200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2935961307430934603507566655051789384637443729231677048843986131212137222223427895844160433897720558756045735354888277667593418043421462566277465989395251200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1047727797050 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2935961307430934603507566655051789384637443729231677048843986131212137222223427895844160433897720558756045735354888277667593418043421462566277465989395251200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-141637496665874213878676760382738577475277868909899905745529828374133008097552051987522050037417897295007681489070712281196100501022557340107968083737233673 : Int) * 1047727797050 + (1 : Int) * 2935961307430934603507566655051789384637443729231677048843986131212137222223427895844160433897720558756045735354888277667593418043421462566277465989395251200) * (2935961307430934603507566655051789384637443729231677048843986131212137222223427895844160433897720558756045735354888277667593418043421462566277465989395251200 : Int) = (-141637496663071996245721448305760437463972162964148274196573133593039831286325883496678698411325654891141108844761345825454905772674108566799342175532140809 : Int) * 2935961307430934603507566655051789384637443729231677048843986131212137222223427895844160433897720558756045735354888277667593418043421462566277465989395251200 * 1047727797050 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082F01LogY) * q11EdgeS000G039082F01LogP6) / ((1 : Rat) - (q11EdgeS000G039082F01LogY ^ 2))))) + ((q11EdgeS000G039082F01LogUp - q11EdgeS000G039082F01LogDown) / q11EdgeS000G039082F01LogDown)) = N3.frac (-141637496663071996245721448305760437463972162964148274196573133593039831286325883496678698411325654891141108844761345825454905772674108566799342175532140809) (2935961307430934603507566655051789384637443729231677048843986131212137222223427895844160433897720558756045735354888277667593418043421462566277465989395251200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G039082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2935961307430934603507566655051789384637443729231677048843986131212137222223427895844160433897720558756045735354888277667593418043421462566277465989395251200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (55999017857187931127692540265117442791699289879449406601791117309801811642139966885455330541567240882035174090478673508979671822422436953855084724224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-141637496663071996245721448305760437463972162964148274196573133593039831286325883496678698411325654891141108844761345825454905772674108566799342175532140809 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 2935961307430934603507566655051789384637443729231677048843986131212137222223427895844160433897720558756045735354888277667593418043421462566277465989395251200) * (55999017857187931127692540265117442791699289879449406601791117309801811642139966885455330541567240882035174090478673508979671822422436953855084724224000000000000000000000 : Int) = (152560724511190424259410711117607728219346609678647208346632627863505390395027300213509842581788718450491669177141620703539877879149770584513458871480448387015877642813403 : Int) * 2935961307430934603507566655051789384637443729231677048843986131212137222223427895844160433897720558756045735354888277667593418043421462566277465989395251200 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082F01LogY) * q11EdgeS000G039082F01LogP6) / ((1 : Rat) - (q11EdgeS000G039082F01LogY ^ 2))))) + ((q11EdgeS000G039082F01LogUp - q11EdgeS000G039082F01LogDown) / q11EdgeS000G039082F01LogDown)) + ((q11EdgeS000G039082F01LogK : Rat) * L2.hi)) = N3.frac (152560724511190424259410711117607728219346609678647208346632627863505390395027300213509842581788718450491669177141620703539877879149770584513458871480448387015877642813403) (55999017857187931127692540265117442791699289879449406601791117309801811642139966885455330541567240882035174090478673508979671822422436953855084724224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (167997053571563793383077620795352328375097869638348219805373351929405434926419900656365991624701722646105522271436020526939015467267310861565254172672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2995450580396 : Int) * 167997053571563793383077620795352328375097869638348219805373351929405434926419900656365991624701722646105522271436020526939015467267310861565254172672000000000000000000000 ≤ (457682173533410928597800719567845900988331271598560080296016919527779685770195753775156408352683507606622352407522976455554121667557520117225436275722051807303215173468271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19686013396294809549410695112550415763429869247837922816767082752416523969348692447956035648816975868168410966791596039433013846610355713309130248448800178480854698295296 rfl
  have hInt115 : (457682173533410928597800719567845900988331271598560080296016919527779685770195753775156408352683507606622352407522976455554121667557520117225436275722051807303215173468271 : Int) * 1099511627776 < ((2995450580396 : Int)+1) * 167997053571563793383077620795352328375097869638348219805373351929405434926419900656365991624701722646105522271436020526939015467267310861565254172672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148311040175268983833666925682801912611668000390510296988606269176988910957071208208409955975884746777937111304644424487506001620656955148256123924223199821519145301704703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082F01LogY) * q11EdgeS000G039082F01LogP6) / ((1 : Rat) - (q11EdgeS000G039082F01LogY ^ 2))))) + ((q11EdgeS000G039082F01LogK : Rat) * L2.lo))) = N3.frac (2995450580396) 1099511627776 := root129_rdn_cert (2995450580396 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (55999017857187931127692540265117442791699289879449406601791117309801811642139966885455330541567240882035174090478673508979671822422436953855084724224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2995450580398 : Int)-1) * 55999017857187931127692540265117442791699289879449406601791117309801811642139966885455330541567240882035174090478673508979671822422436953855084724224000000000000000000000 < (152560724511190424259410711117607728219346609678647208346632627863505390395027300213509842581788718450491669177141620703539877879149770584513458871480448387015877642813403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9329750218427810937237165727118939626835150711808505070314998096587043567309074944960203118891204592990716604086900482343374335001896955106303529253250207010640759881727 rfl
  have hInt119 : (152560724511190424259410711117607728219346609678647208346632627863505390395027300213509842581788718450491669177141620703539877879149770584513458871480448387015877642813403 : Int) * 1099511627776 ≤ (2995450580398 : Int) * 55999017857187931127692540265117442791699289879449406601791117309801811642139966885455330541567240882035174090478673508979671822422436953855084724224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46669267638760120190455374537998503164864139167640901531476119213214768074830891940495127422676036289044457486391773026636297487420539998748781194970749792989359240118272 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082F01LogY) * q11EdgeS000G039082F01LogP6) / ((1 : Rat) - (q11EdgeS000G039082F01LogY ^ 2))))) + ((q11EdgeS000G039082F01LogUp - q11EdgeS000G039082F01LogDown) / q11EdgeS000G039082F01LogDown)) + ((q11EdgeS000G039082F01LogK : Rat) * L2.hi))) = N3.frac (2995450580398) 1099511627776 := root129_rup_cert (2995450580398 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G039082F01LogPositive.lo = N3.frac (748862645099) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G039082F01LogPositive.hi = N3.frac (1497725290199) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2995450580396 : Int) * 274877906944 = (748862645099 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082F01LogY) * q11EdgeS000G039082F01LogP6) / ((1 : Rat) - (q11EdgeS000G039082F01LogY ^ 2))))) + ((q11EdgeS000G039082F01LogK : Rat) * L2.lo))) = q11EdgeS000G039082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2995450580398 : Int) * 549755813888 = (1497725290199 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G039082F01LogY * q11EdgeS000G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082F01LogY) * q11EdgeS000G039082F01LogP6) / ((1 : Rat) - (q11EdgeS000G039082F01LogY ^ 2))))) + ((q11EdgeS000G039082F01LogUp - q11EdgeS000G039082F01LogDown) / q11EdgeS000G039082F01LogDown)) + ((q11EdgeS000G039082F01LogK : Rat) * L2.hi))) = q11EdgeS000G039082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G039082F01LogValue : QI := ⟨((748862645099 : Rat) / 274877906944), ((1497725290199 : Rat) / 549755813888)⟩
theorem q11EdgeS000G039082F01LogValue_exact : logI q11EdgeS000G039082F01LogArgument = q11EdgeS000G039082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G039082F01LogArgument q11EdgeS000G039082F01LogK q11EdgeS000G039082F01LogPositive q11EdgeS000G039082F01LogValue q11EdgeS000G039082F01LogK_exact q11EdgeS000G039082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F01LogArgument = N3.frac (381861603277967779248559044373135768653982601) (25045941929481746637651382504050840025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25045941929481746637651382504050840025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25045941929481746637651382504050840024999999 rfl
  have hInt7 : (0 : Int) * 25045941929481746637651382504050840025000000 < (381861603277967779248559044373135768653982601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381861603277967779248559044373135768653982600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G039082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082F01LogPositive.lo = N3.frac (748862645099) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G039082F01LogPositive.hi = N3.frac (1497725290199) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G039082F01LogValue.lo = N3.frac (748862645099) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G039082F01LogValue.hi = N3.frac (1497725290199) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (748862645099 : Int) * 274877906944 = (748862645099 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G039082F01LogPositive.lo = q11EdgeS000G039082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1497725290199 : Int) * 549755813888 = (1497725290199 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G039082F01LogPositive.hi = q11EdgeS000G039082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G039082F01AtanMagnitude : Rat := ((19538198395286125146301 : Rat) / 346996749850000000000)
def q11EdgeS000G039082F01AtanReduced : Rat := ((346996749850000000000 : Rat) / 19538198395286125146301)
def q11EdgeS000G039082F01AtanRatio : Rat := ((346996749850000000000 : Rat) / 19538198395286125146301)
def q11EdgeS000G039082F01AtanDown : Rat := ((9763616725 : Rat) / 549755813888)
def q11EdgeS000G039082F01AtanUp : Rat := ((19527233451 : Rat) / 1099511627776)
def q11EdgeS000G039082F01AtanIndex : Nat := 0
theorem q11EdgeS000G039082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G039082F01AtanArgument = q11EdgeS000G039082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G039082F01AtanArgument = N3.frac (19538198395286125146301) (346996749850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (0 : Int) * 346996749850000000000 ≤ (19538198395286125146301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19538198395286125146301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G039082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G039082F01AtanMagnitude = N3.frac (19538198395286125146301) (346996749850000000000) := rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19538198395286125146301 : Int) * 346996749850000000000 = (19538198395286125146301 : Int) * 346996749850000000000 := rfl
  have hBridge11 : q11EdgeS000G039082F01AtanArgument = q11EdgeS000G039082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G039082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G039082F01AtanMagnitude = q11EdgeS000G039082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G039082F01AtanMagnitude = N3.frac (19538198395286125146301) (346996749850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (1 : Int) * 346996749850000000000 < (19538198395286125146301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19191201645436125146300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G039082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19538198395286125146301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19538198395286125146301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 346996749850000000000 * (19538198395286125146301 : Int) = (346996749850000000000 : Int) * 1 * (19538198395286125146301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G039082F01AtanMagnitude) = N3.frac (346996749850000000000) (19538198395286125146301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G039082F01AtanReduced = N3.frac (346996749850000000000) (19538198395286125146301) := rfl
  have hInt14 : (19538198395286125146301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19538198395286125146301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (346996749850000000000 : Int) * 19538198395286125146301 = (346996749850000000000 : Int) * 19538198395286125146301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G039082F01AtanMagnitude) = q11EdgeS000G039082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G039082F01AtanIndex_exact : atIdx q11EdgeS000G039082F01AtanReduced = q11EdgeS000G039082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G039082F01AtanReduced = N3.frac (346996749850000000000) (19538198395286125146301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19538198395286125146301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19538198395286125146300 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (346996749850000000000 : Int) * 8 < (1 : Int) * 19538198395286125146301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16762224396486125146300 rfl
  have hBridge13 : q11EdgeS000G039082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G039082F01AtanIndex]
theorem q11EdgeS000G039082F01AtanRatio_exact : (q11EdgeS000G039082F01AtanReduced - (q11EdgeS000G039082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G039082F01AtanReduced * ((q11EdgeS000G039082F01AtanIndex : Rat) / 4)) = q11EdgeS000G039082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G039082F01AtanReduced = N3.frac (346996749850000000000) (19538198395286125146301) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G039082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G039082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G039082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G039082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19538198395286125146301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19538198395286125146301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((346996749850000000000 : Int) * 1 - (0 : Int) * 19538198395286125146301) * (19538198395286125146301 : Int) = (346996749850000000000 : Int) * 19538198395286125146301 * 1 := rfl
  have hBridge16 : (q11EdgeS000G039082F01AtanReduced - ((q11EdgeS000G039082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (346996749850000000000) (19538198395286125146301) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19538198395286125146301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (346996749850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19538198395286125146301 * 1 := rfl
  have hBridge22 : (q11EdgeS000G039082F01AtanReduced * ((q11EdgeS000G039082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G039082F01AtanReduced * ((q11EdgeS000G039082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19538198395286125146301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19538198395286125146301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (346996749850000000000 : Int) * 1 * (19538198395286125146301 : Int) = (346996749850000000000 : Int) * 19538198395286125146301 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082F01AtanReduced - ((q11EdgeS000G039082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082F01AtanReduced * ((q11EdgeS000G039082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (346996749850000000000) (19538198395286125146301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G039082F01AtanRatio = N3.frac (346996749850000000000) (19538198395286125146301) := rfl
  have hInt35 : (19538198395286125146301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19538198395286125146301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (346996749850000000000 : Int) * 19538198395286125146301 = (346996749850000000000 : Int) * 19538198395286125146301 := rfl
  have hBridge38 : ((q11EdgeS000G039082F01AtanReduced - ((q11EdgeS000G039082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082F01AtanReduced * ((q11EdgeS000G039082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G039082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G039082F01AtanDown_exact : rdn q11EdgeS000G039082F01AtanRatio = q11EdgeS000G039082F01AtanDown := by
  have hBridge1 : q11EdgeS000G039082F01AtanRatio = N3.frac (346996749850000000000) (19538198395286125146301) := rfl
  have hInt2 : 0 < (19538198395286125146301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19527233450 : Int) * 19538198395286125146301 ≤ (346996749850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3387438555864969031550 rfl
  have hInt4 : (346996749850000000000 : Int) * 1099511627776 < ((19527233450 : Int)+1) * 19538198395286125146301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16150759839421156114750 rfl
  have hBridge5 : (rdn q11EdgeS000G039082F01AtanRatio) = N3.frac (19527233450) 1099511627776 := root129_rdn_cert (19527233450 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082F01AtanDown = N3.frac (9763616725) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19527233450 : Int) * 549755813888 = (9763616725 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G039082F01AtanRatio) = q11EdgeS000G039082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G039082F01AtanUp_exact : rup q11EdgeS000G039082F01AtanRatio = q11EdgeS000G039082F01AtanUp := by
  have hBridge1 : q11EdgeS000G039082F01AtanRatio = N3.frac (346996749850000000000) (19538198395286125146301) := rfl
  have hInt2 : 0 < (19538198395286125146301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19527233451 : Int)-1) * 19538198395286125146301 < (346996749850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3387438555864969031549 rfl
  have hInt4 : (346996749850000000000 : Int) * 1099511627776 ≤ (19527233451 : Int) * 19538198395286125146301 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16150759839421156114751 rfl
  have hBridge5 : (rup q11EdgeS000G039082F01AtanRatio) = N3.frac (19527233451) 1099511627776 := root129_rup_cert (19527233451 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082F01AtanUp = N3.frac (19527233451) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19527233451 : Int) * 1099511627776 = (19527233451 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G039082F01AtanRatio) = q11EdgeS000G039082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G039082F01AtanH0 : Rat := ((1747374078510697215525952491137091285353429724957096900250697579476694746315709304581861259660743016863345875492802208857 : Rat) / (693 * 2 ^ 390))
def q11EdgeS000G039082F01AtanH1 : Rat := ((1927029877080748034952512321774953474343735122855368457562806621413078001380294385621746302339551 : Rat) / (693 * 2 ^ 312))
def q11EdgeS000G039082F01AtanH2 : Rat := ((19127331645631009383193930821889616548783844678601082885900241602147026637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G039082F01AtanH3 : Rat := ((9040823492321978552729514961828703235433861489039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G039082F01AtanH4 : Rat := ((3323688050036255932911359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G039082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082F01AtanP1 : Rat := ((95328211552699725625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G039082F01AtanP2 : Rat := ((9087467917836273433521200455950281640625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G039082F01AtanP3 : Rat := ((866292064149867962138501840417768823371271733289912353515625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G039082F01AtanP4 : Rat := ((82582073157703534883626036221161249991016687181377463504096828165258941650390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G039082F01AtanP5 : Rat := ((7872401340438088024638584311257228828709521549064302831507120488041315249656514939670658111572265625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G039082F01AtanP6 : Rat := ((750461940409038948519333632482162573678804100363841395882673380342321575811024965842860949618508645377218723297119140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G039082F01AtanH6_exact : hsum (-q11EdgeS000G039082F01AtanDown ^ 2) 6 0 = q11EdgeS000G039082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G039082F01AtanDown = N3.frac (9763616725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9763616725 : Int) * (9763616725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (95328211552699725625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F01AtanDown ^ 2) = (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) := pow_two q11EdgeS000G039082F01AtanDown
  have hBridge8 : (q11EdgeS000G039082F01AtanDown ^ 2) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F01AtanDown ^ 2)) = N3.frac (-95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G039082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G039082F01AtanH5_exact : hsum (-q11EdgeS000G039082F01AtanDown ^ 2) 5 1 = q11EdgeS000G039082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G039082F01AtanDown = N3.frac (9763616725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9763616725 : Int) * (9763616725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (95328211552699725625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F01AtanDown ^ 2) = (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) := pow_two q11EdgeS000G039082F01AtanDown
  have hBridge8 : (q11EdgeS000G039082F01AtanDown ^ 2) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F01AtanDown ^ 2)) = N3.frac (-95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-95328211552699725625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F01AtanDown ^ 2)) * q11EdgeS000G039082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082F01AtanDown ^ 2)) * q11EdgeS000G039082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082F01AtanDown ^ 2)) * q11EdgeS000G039082F01AtanH6)) = q11EdgeS000G039082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F01AtanDown ^ 2) 5 0 q11EdgeS000G039082F01AtanH6 q11EdgeS000G039082F01AtanH5 q11EdgeS000G039082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fd3bc7ea4f75396b : q11EdgeS000G039082F01AtanH4 = N3.frac (3323688050036255932911359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G039082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F01AtanH4_exact : hsum (-q11EdgeS000G039082F01AtanDown ^ 2) 4 2 = q11EdgeS000G039082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G039082F01AtanDown = N3.frac (9763616725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9763616725 : Int) * (9763616725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (95328211552699725625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F01AtanDown ^ 2) = (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) := pow_two q11EdgeS000G039082F01AtanDown
  have hBridge8 : (q11EdgeS000G039082F01AtanDown ^ 2) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F01AtanDown ^ 2)) = N3.frac (-95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F01AtanH4 = N3.frac (3323688050036255932911359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fd3bc7ea4f75396b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-95328211552699725625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-95328211552699725625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F01AtanDown ^ 2)) * q11EdgeS000G039082F01AtanH5) = N3.frac (-95328211552699725625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-95328211552699725625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323688050036255932911359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082F01AtanDown ^ 2)) * q11EdgeS000G039082F01AtanH5)) = N3.frac (3323688050036255932911359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323688050036255932911359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323688050036255932911359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082F01AtanDown ^ 2)) * q11EdgeS000G039082F01AtanH5)) = q11EdgeS000G039082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F01AtanDown ^ 2) 4 1 q11EdgeS000G039082F01AtanH5 q11EdgeS000G039082F01AtanH4 q11EdgeS000G039082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e6c1652356c27f24 : q11EdgeS000G039082F01AtanH3 = N3.frac (9040823492321978552729514961828703235433861489039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G039082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F01AtanH3_exact : hsum (-q11EdgeS000G039082F01AtanDown ^ 2) 3 3 = q11EdgeS000G039082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G039082F01AtanDown = N3.frac (9763616725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9763616725 : Int) * (9763616725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (95328211552699725625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F01AtanDown ^ 2) = (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) := pow_two q11EdgeS000G039082F01AtanDown
  have hBridge8 : (q11EdgeS000G039082F01AtanDown ^ 2) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F01AtanDown ^ 2)) = N3.frac (-95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F01AtanH3 = N3.frac (9040823492321978552729514961828703235433861489039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e6c1652356c27f24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F01AtanH4 = N3.frac (3323688050036255932911359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fd3bc7ea4f75396b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-95328211552699725625 : Int) * (3323688050036255932911359 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-316841237569036236540705800471135526745874375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F01AtanDown ^ 2)) * q11EdgeS000G039082F01AtanH4) = N3.frac (-316841237569036236540705800471135526745874375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-316841237569036236540705800471135526745874375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040823492321978552729514961828703235433861489039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082F01AtanDown ^ 2)) * q11EdgeS000G039082F01AtanH4)) = N3.frac (9040823492321978552729514961828703235433861489039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040823492321978552729514961828703235433861489039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040823492321978552729514961828703235433861489039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082F01AtanDown ^ 2)) * q11EdgeS000G039082F01AtanH4)) = q11EdgeS000G039082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F01AtanDown ^ 2) 3 2 q11EdgeS000G039082F01AtanH4 q11EdgeS000G039082F01AtanH3 q11EdgeS000G039082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ed6d340f2cff58e6 : q11EdgeS000G039082F01AtanH2 = N3.frac (19127331645631009383193930821889616548783844678601082885900241602147026637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G039082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F01AtanH2_exact : hsum (-q11EdgeS000G039082F01AtanDown ^ 2) 2 4 = q11EdgeS000G039082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G039082F01AtanDown = N3.frac (9763616725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9763616725 : Int) * (9763616725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (95328211552699725625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F01AtanDown ^ 2) = (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) := pow_two q11EdgeS000G039082F01AtanDown
  have hBridge8 : (q11EdgeS000G039082F01AtanDown ^ 2) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F01AtanDown ^ 2)) = N3.frac (-95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F01AtanH2 = N3.frac (19127331645631009383193930821889616548783844678601082885900241602147026637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ed6d340f2cff58e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F01AtanH3 = N3.frac (9040823492321978552729514961828703235433861489039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e6c1652356c27f24
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-95328211552699725625 : Int) * (9040823492321978552729514961828703235433861489039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-861845534486687115042485668459601082125878451045729002055109244924375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F01AtanDown ^ 2)) * q11EdgeS000G039082F01AtanH3) = N3.frac (-861845534486687115042485668459601082125878451045729002055109244924375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-861845534486687115042485668459601082125878451045729002055109244924375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19127331645631009383193930821889616548783844678601082885900241602147026637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082F01AtanDown ^ 2)) * q11EdgeS000G039082F01AtanH3)) = N3.frac (19127331645631009383193930821889616548783844678601082885900241602147026637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19127331645631009383193930821889616548783844678601082885900241602147026637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19127331645631009383193930821889616548783844678601082885900241602147026637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082F01AtanDown ^ 2)) * q11EdgeS000G039082F01AtanH3)) = q11EdgeS000G039082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F01AtanDown ^ 2) 2 3 q11EdgeS000G039082F01AtanH3 q11EdgeS000G039082F01AtanH2 q11EdgeS000G039082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e25fd247d1c2ad08 : q11EdgeS000G039082F01AtanH1 = N3.frac (1927029877080748034952512321774953474343735122855368457562806621413078001380294385621746302339551) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G039082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F01AtanH1_exact : hsum (-q11EdgeS000G039082F01AtanDown ^ 2) 1 5 = q11EdgeS000G039082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G039082F01AtanDown = N3.frac (9763616725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9763616725 : Int) * (9763616725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (95328211552699725625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F01AtanDown ^ 2) = (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) := pow_two q11EdgeS000G039082F01AtanDown
  have hBridge8 : (q11EdgeS000G039082F01AtanDown ^ 2) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F01AtanDown ^ 2)) = N3.frac (-95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F01AtanH1 = N3.frac (1927029877080748034952512321774953474343735122855368457562806621413078001380294385621746302339551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e25fd247d1c2ad08
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F01AtanH2 = N3.frac (19127331645631009383193930821889616548783844678601082885900241602147026637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ed6d340f2cff58e6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-95328211552699725625 : Int) * (19127331645631009383193930821889616548783844678601082885900241602147026637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-364674863510672208620545901478316567299035989892440319094204395253079304580485688035893294625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F01AtanDown ^ 2)) * q11EdgeS000G039082F01AtanH2) = N3.frac (-364674863510672208620545901478316567299035989892440319094204395253079304580485688035893294625) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-364674863510672208620545901478316567299035989892440319094204395253079304580485688035893294625 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1927029877080748034952512321774953474343735122855368457562806621413078001380294385621746302339551 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082F01AtanDown ^ 2)) * q11EdgeS000G039082F01AtanH2)) = N3.frac (1927029877080748034952512321774953474343735122855368457562806621413078001380294385621746302339551) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1927029877080748034952512321774953474343735122855368457562806621413078001380294385621746302339551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1927029877080748034952512321774953474343735122855368457562806621413078001380294385621746302339551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082F01AtanDown ^ 2)) * q11EdgeS000G039082F01AtanH2)) = q11EdgeS000G039082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F01AtanDown ^ 2) 1 4 q11EdgeS000G039082F01AtanH2 q11EdgeS000G039082F01AtanH1 q11EdgeS000G039082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d87af3d3c1383ab2 : q11EdgeS000G039082F01AtanH0 = N3.frac (1747374078510697215525952491137091285353429724957096900250697579476694746315709304581861259660743016863345875492802208857) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G039082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F01AtanH0_exact : hsum (-q11EdgeS000G039082F01AtanDown ^ 2) 0 6 = q11EdgeS000G039082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G039082F01AtanDown = N3.frac (9763616725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9763616725 : Int) * (9763616725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (95328211552699725625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F01AtanDown ^ 2) = (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) := pow_two q11EdgeS000G039082F01AtanDown
  have hBridge8 : (q11EdgeS000G039082F01AtanDown ^ 2) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F01AtanDown ^ 2)) = N3.frac (-95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F01AtanH0 = N3.frac (1747374078510697215525952491137091285353429724957096900250697579476694746315709304581861259660743016863345875492802208857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d87af3d3c1383ab2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F01AtanH1 = N3.frac (1927029877080748034952512321774953474343735122855368457562806621413078001380294385621746302339551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e25fd247d1c2ad08
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-95328211552699725625 : Int) * (1927029877080748034952512321774953474343735122855368457562806621413078001380294385621746302339551 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-183700311790726497047495384478274129466871166586590366145129588411505693734980455584277275912761637709689133285694375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F01AtanDown ^ 2)) * q11EdgeS000G039082F01AtanH1) = N3.frac (-183700311790726497047495384478274129466871166586590366145129588411505693734980455584277275912761637709689133285694375) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-183700311790726497047495384478274129466871166586590366145129588411505693734980455584277275912761637709689133285694375 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1747374078510697215525952491137091285353429724957096900250697579476694746315709304581861259660743016863345875492802208857 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082F01AtanDown ^ 2)) * q11EdgeS000G039082F01AtanH1)) = N3.frac (1747374078510697215525952491137091285353429724957096900250697579476694746315709304581861259660743016863345875492802208857) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1747374078510697215525952491137091285353429724957096900250697579476694746315709304581861259660743016863345875492802208857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1747374078510697215525952491137091285353429724957096900250697579476694746315709304581861259660743016863345875492802208857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082F01AtanDown ^ 2)) * q11EdgeS000G039082F01AtanH1)) = q11EdgeS000G039082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F01AtanDown ^ 2) 0 5 q11EdgeS000G039082F01AtanH1 q11EdgeS000G039082F01AtanH0 q11EdgeS000G039082F01AtanH1_exact hBridge33
theorem q11EdgeS000G039082F01AtanP0_exact : (q11EdgeS000G039082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G039082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G039082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_adbf40778c92207e : q11EdgeS000G039082F01AtanP1 = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G039082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F01AtanP1_exact : (q11EdgeS000G039082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G039082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G039082F01AtanP1 = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_adbf40778c92207e
  have hBridge2 : q11EdgeS000G039082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082F01AtanDown = N3.frac (9763616725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9763616725 : Int) * (9763616725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (95328211552699725625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F01AtanDown ^ 2) = (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) := pow_two q11EdgeS000G039082F01AtanDown
  have hBridge10 : (q11EdgeS000G039082F01AtanDown ^ 2) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (95328211552699725625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (95328211552699725625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F01AtanP0 * (q11EdgeS000G039082F01AtanDown ^ 2)) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95328211552699725625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (95328211552699725625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F01AtanP0 * (q11EdgeS000G039082F01AtanDown ^ 2)) = q11EdgeS000G039082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F01AtanDown ^ 2) 0 q11EdgeS000G039082F01AtanP0 q11EdgeS000G039082F01AtanP1 q11EdgeS000G039082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d170b5597542eb69 : q11EdgeS000G039082F01AtanP2 = N3.frac (9087467917836273433521200455950281640625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G039082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F01AtanP2_exact : (q11EdgeS000G039082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G039082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G039082F01AtanP2 = N3.frac (9087467917836273433521200455950281640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d170b5597542eb69
  have hBridge2 : q11EdgeS000G039082F01AtanP1 = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_adbf40778c92207e
  have hBridge3 : q11EdgeS000G039082F01AtanDown = N3.frac (9763616725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9763616725 : Int) * (9763616725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (95328211552699725625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F01AtanDown ^ 2) = (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) := pow_two q11EdgeS000G039082F01AtanDown
  have hBridge10 : (q11EdgeS000G039082F01AtanDown ^ 2) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95328211552699725625 : Int) * (95328211552699725625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (9087467917836273433521200455950281640625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F01AtanP1 * (q11EdgeS000G039082F01AtanDown ^ 2)) = N3.frac (9087467917836273433521200455950281640625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9087467917836273433521200455950281640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (9087467917836273433521200455950281640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F01AtanP1 * (q11EdgeS000G039082F01AtanDown ^ 2)) = q11EdgeS000G039082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F01AtanDown ^ 2) 1 q11EdgeS000G039082F01AtanP1 q11EdgeS000G039082F01AtanP2 q11EdgeS000G039082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f1b5a59d054cf71f : q11EdgeS000G039082F01AtanP3 = N3.frac (866292064149867962138501840417768823371271733289912353515625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G039082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F01AtanP3_exact : (q11EdgeS000G039082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G039082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G039082F01AtanP3 = N3.frac (866292064149867962138501840417768823371271733289912353515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f1b5a59d054cf71f
  have hBridge2 : q11EdgeS000G039082F01AtanP2 = N3.frac (9087467917836273433521200455950281640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d170b5597542eb69
  have hBridge3 : q11EdgeS000G039082F01AtanDown = N3.frac (9763616725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9763616725 : Int) * (9763616725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (95328211552699725625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F01AtanDown ^ 2) = (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) := pow_two q11EdgeS000G039082F01AtanDown
  have hBridge10 : (q11EdgeS000G039082F01AtanDown ^ 2) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9087467917836273433521200455950281640625 : Int) * (95328211552699725625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (866292064149867962138501840417768823371271733289912353515625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F01AtanP2 * (q11EdgeS000G039082F01AtanDown ^ 2)) = N3.frac (866292064149867962138501840417768823371271733289912353515625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (866292064149867962138501840417768823371271733289912353515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (866292064149867962138501840417768823371271733289912353515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F01AtanP2 * (q11EdgeS000G039082F01AtanDown ^ 2)) = q11EdgeS000G039082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F01AtanDown ^ 2) 2 q11EdgeS000G039082F01AtanP2 q11EdgeS000G039082F01AtanP3 q11EdgeS000G039082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_92dee13e4cd610bd : q11EdgeS000G039082F01AtanP4 = N3.frac (82582073157703534883626036221161249991016687181377463504096828165258941650390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G039082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F01AtanP4_exact : (q11EdgeS000G039082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G039082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G039082F01AtanP4 = N3.frac (82582073157703534883626036221161249991016687181377463504096828165258941650390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_92dee13e4cd610bd
  have hBridge2 : q11EdgeS000G039082F01AtanP3 = N3.frac (866292064149867962138501840417768823371271733289912353515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f1b5a59d054cf71f
  have hBridge3 : q11EdgeS000G039082F01AtanDown = N3.frac (9763616725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9763616725 : Int) * (9763616725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (95328211552699725625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F01AtanDown ^ 2) = (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) := pow_two q11EdgeS000G039082F01AtanDown
  have hBridge10 : (q11EdgeS000G039082F01AtanDown ^ 2) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (866292064149867962138501840417768823371271733289912353515625 : Int) * (95328211552699725625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (82582073157703534883626036221161249991016687181377463504096828165258941650390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F01AtanP3 * (q11EdgeS000G039082F01AtanDown ^ 2)) = N3.frac (82582073157703534883626036221161249991016687181377463504096828165258941650390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82582073157703534883626036221161249991016687181377463504096828165258941650390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (82582073157703534883626036221161249991016687181377463504096828165258941650390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F01AtanP3 * (q11EdgeS000G039082F01AtanDown ^ 2)) = q11EdgeS000G039082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F01AtanDown ^ 2) 3 q11EdgeS000G039082F01AtanP3 q11EdgeS000G039082F01AtanP4 q11EdgeS000G039082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_da90434b99ff8977 : q11EdgeS000G039082F01AtanP5 = N3.frac (7872401340438088024638584311257228828709521549064302831507120488041315249656514939670658111572265625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G039082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F01AtanP5_exact : (q11EdgeS000G039082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G039082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G039082F01AtanP5 = N3.frac (7872401340438088024638584311257228828709521549064302831507120488041315249656514939670658111572265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_da90434b99ff8977
  have hBridge2 : q11EdgeS000G039082F01AtanP4 = N3.frac (82582073157703534883626036221161249991016687181377463504096828165258941650390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_92dee13e4cd610bd
  have hBridge3 : q11EdgeS000G039082F01AtanDown = N3.frac (9763616725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9763616725 : Int) * (9763616725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (95328211552699725625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F01AtanDown ^ 2) = (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) := pow_two q11EdgeS000G039082F01AtanDown
  have hBridge10 : (q11EdgeS000G039082F01AtanDown ^ 2) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82582073157703534883626036221161249991016687181377463504096828165258941650390625 : Int) * (95328211552699725625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (7872401340438088024638584311257228828709521549064302831507120488041315249656514939670658111572265625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F01AtanP4 * (q11EdgeS000G039082F01AtanDown ^ 2)) = N3.frac (7872401340438088024638584311257228828709521549064302831507120488041315249656514939670658111572265625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7872401340438088024638584311257228828709521549064302831507120488041315249656514939670658111572265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (7872401340438088024638584311257228828709521549064302831507120488041315249656514939670658111572265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F01AtanP4 * (q11EdgeS000G039082F01AtanDown ^ 2)) = q11EdgeS000G039082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F01AtanDown ^ 2) 4 q11EdgeS000G039082F01AtanP4 q11EdgeS000G039082F01AtanP5 q11EdgeS000G039082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7de2f0b718458803 : q11EdgeS000G039082F01AtanP6 = N3.frac (750461940409038948519333632482162573678804100363841395882673380342321575811024965842860949618508645377218723297119140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G039082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F01AtanP6_exact : (q11EdgeS000G039082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G039082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G039082F01AtanP6 = N3.frac (750461940409038948519333632482162573678804100363841395882673380342321575811024965842860949618508645377218723297119140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7de2f0b718458803
  have hBridge2 : q11EdgeS000G039082F01AtanP5 = N3.frac (7872401340438088024638584311257228828709521549064302831507120488041315249656514939670658111572265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_da90434b99ff8977
  have hBridge3 : q11EdgeS000G039082F01AtanDown = N3.frac (9763616725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9763616725 : Int) * (9763616725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (95328211552699725625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F01AtanDown ^ 2) = (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanDown) := pow_two q11EdgeS000G039082F01AtanDown
  have hBridge10 : (q11EdgeS000G039082F01AtanDown ^ 2) = N3.frac (95328211552699725625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7872401340438088024638584311257228828709521549064302831507120488041315249656514939670658111572265625 : Int) * (95328211552699725625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (750461940409038948519333632482162573678804100363841395882673380342321575811024965842860949618508645377218723297119140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F01AtanP5 * (q11EdgeS000G039082F01AtanDown ^ 2)) = N3.frac (750461940409038948519333632482162573678804100363841395882673380342321575811024965842860949618508645377218723297119140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (750461940409038948519333632482162573678804100363841395882673380342321575811024965842860949618508645377218723297119140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (750461940409038948519333632482162573678804100363841395882673380342321575811024965842860949618508645377218723297119140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F01AtanP5 * (q11EdgeS000G039082F01AtanDown ^ 2)) = q11EdgeS000G039082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F01AtanDown ^ 2) 5 q11EdgeS000G039082F01AtanP5 q11EdgeS000G039082F01AtanP6 q11EdgeS000G039082F01AtanP5_exact hBridge19
def q11EdgeS000G039082F01AtanSeries : QI := ⟨((67031606140582285062266335515367304299817823541385938215999673781923684026700008310373261677516823958400138146733999319375516329585388599705311351469858775 : Rat) / (9009 * 2 ^ 507)), ((67031606144015370107417698811302565293435259043100701902938571207382484204921300739762889077822028813263178488623744246859095301222032178402060699898126377 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G039082F01AtanShifted : QI := ⟨((67031606140582285062266335515367304299817823541385938215999673781923684026700008310373261677516823958400138146733999319375516329585388599705311351469858775 : Rat) / (9009 * 2 ^ 507)), ((67031606144015370107417698811302565293435259043100701902938571207382484204921300739762889077822028813263178488623744246859095301222032178402060699898126377 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G039082F01AtanPositive : QI := ⟨((559070575365245041271749712936614936798143343098017930690415735666352034308086616738132499078116334263546570679361977379051168809554041313726091854727487499592985100882471 : Rat) / (859165191650390625 * 2 ^ 507)), ((559070575365572445776909562859493061029678747697026058072200510777440983646888236693949110539590125501990594165443935203817125247572073800996337772765881642301874059931097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G039082F01AtanValue : QI := ⟨((1707583645397 : Rat) / 1099511627776), ((1707583645399 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_aaa0cfb652609b6b : q11EdgeS000G039082F01AtanSeries.lo = N3.frac (67031606140582285062266335515367304299817823541385938215999673781923684026700008310373261677516823958400138146733999319375516329585388599705311351469858775) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5ffa60cd4e20bb09 : q11EdgeS000G039082F01AtanSeries.hi = N3.frac (67031606144015370107417698811302565293435259043100701902938571207382484204921300739762889077822028813263178488623744246859095301222032178402060699898126377) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F01AtanSeries_exact : atser q11EdgeS000G039082F01AtanRatio = q11EdgeS000G039082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G039082F01AtanRatio q11EdgeS000G039082F01AtanDown q11EdgeS000G039082F01AtanUp q11EdgeS000G039082F01AtanH0 q11EdgeS000G039082F01AtanP6 q11EdgeS000G039082F01AtanSeries
    q11EdgeS000G039082F01AtanDown_exact q11EdgeS000G039082F01AtanUp_exact q11EdgeS000G039082F01AtanH0_exact q11EdgeS000G039082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F01AtanDown = N3.frac (9763616725) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G039082F01AtanUp = N3.frac (19527233451) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G039082F01AtanH0 = N3.frac (1747374078510697215525952491137091285353429724957096900250697579476694746315709304581861259660743016863345875492802208857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d87af3d3c1383ab2
  have hBridge7 : q11EdgeS000G039082F01AtanP6 = N3.frac (750461940409038948519333632482162573678804100363841395882673380342321575811024965842860949618508645377218723297119140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7de2f0b718458803
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (9763616725 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9763616725 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G039082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (9763616725 : Int) * (1747374078510697215525952491137091285353429724957096900250697579476694746315709304581861259660743016863345875492802208857 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (17060690777778506424920119414021518741528493998703261202733367579895673572847691496453579726453198345373920829421291263513148333325 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanH0) = N3.frac (17060690777778506424920119414021518741528493998703261202733367579895673572847691496453579726453198345373920829421291263513148333325) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9763616725 : Int) * (750461940409038948519333632482162573678804100363841395882673380342321575811024965842860949618508645377218723297119140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (7327222752853646018939779839957845768539416492310980438087415954022577162916878795895910889544653379562106660766899585723876953125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanP6) = N3.frac (7327222752853646018939779839957845768539416492310980438087415954022577162916878795895910889544653379562106660766899585723876953125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7327222752853646018939779839957845768539416492310980438087415954022577162916878795895910889544653379562106660766899585723876953125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (7327222752853646018939779839957845768539416492310980438087415954022577162916878795895910889544653379562106660766899585723876953125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanP6) / (13 : Rat)) = N3.frac (7327222752853646018939779839957845768539416492310980438087415954022577162916878795895910889544653379562106660766899585723876953125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((17060690777778506424920119414021518741528493998703261202733367579895673572847691496453579726453198345373920829421291263513148333325 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (7327222752853646018939779839957845768539416492310980438087415954022577162916878795895910889544653379562106660766899585723876953125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (67031606140582285062266335515367304299817823541385938215999673781923684026700008310373261677516823958400138146733999319375516329585388599705311351469858775 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanH0) - ((q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanP6) / (13 : Rat))) = N3.frac (67031606140582285062266335515367304299817823541385938215999673781923684026700008310373261677516823958400138146733999319375516329585388599705311351469858775) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((17060690777778506424920119414021518741528493998703261202733367579895673572847691496453579726453198345373920829421291263513148333325 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (7327222752853646018939779839957845768539416492310980438087415954022577162916878795895910889544653379562106660766899585723876953125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (67031606140582285062276491046102759453200074076244119790234869413182027045587197468885536969464626752411249879226908208959589409417211522531124644926890025 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanH0) + ((q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanP6) / (13 : Rat))) = N3.frac (67031606140582285062276491046102759453200074076244119790234869413182027045587197468885536969464626752411249879226908208959589409417211522531124644926890025) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19527233451 : Int) * 549755813888 - (9763616725 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G039082F01AtanUp - q11EdgeS000G039082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((67031606140582285062276491046102759453200074076244119790234869413182027045587197468885536969464626752411249879226908208959589409417211522531124644926890025 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (67031606144015370107417698811302565293435259043100701902938571207382484204921300739762889077822028813263178488623744246859095301222032178402060699898126377 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanH0) + ((q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G039082F01AtanUp - q11EdgeS000G039082F01AtanDown)) = N3.frac (67031606144015370107417698811302565293435259043100701902938571207382484204921300739762889077822028813263178488623744246859095301222032178402060699898126377) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G039082F01AtanSeries.lo = N3.frac (67031606140582285062266335515367304299817823541385938215999673781923684026700008310373261677516823958400138146733999319375516329585388599705311351469858775) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aaa0cfb652609b6b
  have hBridge52 : q11EdgeS000G039082F01AtanSeries.hi = N3.frac (67031606144015370107417698811302565293435259043100701902938571207382484204921300739762889077822028813263178488623744246859095301222032178402060699898126377) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ffa60cd4e20bb09
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (67031606140582285062266335515367304299817823541385938215999673781923684026700008310373261677516823958400138146733999319375516329585388599705311351469858775 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (67031606140582285062266335515367304299817823541385938215999673781923684026700008310373261677516823958400138146733999319375516329585388599705311351469858775 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanH0) - ((q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanP6) / (13 : Rat))) = q11EdgeS000G039082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (67031606144015370107417698811302565293435259043100701902938571207382484204921300739762889077822028813263178488623744246859095301222032178402060699898126377 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (67031606144015370107417698811302565293435259043100701902938571207382484204921300739762889077822028813263178488623744246859095301222032178402060699898126377 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanH0) + ((q11EdgeS000G039082F01AtanDown * q11EdgeS000G039082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G039082F01AtanUp - q11EdgeS000G039082F01AtanDown)) = q11EdgeS000G039082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a8536b2b8150ab50 : q11EdgeS000G039082F01AtanShifted.lo = N3.frac (67031606140582285062266335515367304299817823541385938215999673781923684026700008310373261677516823958400138146733999319375516329585388599705311351469858775) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d0dd80fadcf92c52 : q11EdgeS000G039082F01AtanShifted.hi = N3.frac (67031606144015370107417698811302565293435259043100701902938571207382484204921300739762889077822028813263178488623744246859095301222032178402060699898126377) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F01AtanShifted_exact : atanS q11EdgeS000G039082F01AtanReduced = q11EdgeS000G039082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G039082F01AtanReduced q11EdgeS000G039082F01AtanRatio q11EdgeS000G039082F01AtanIndex q11EdgeS000G039082F01AtanSeries q11EdgeS000G039082F01AtanShifted
    q11EdgeS000G039082F01AtanIndex_exact q11EdgeS000G039082F01AtanRatio_exact q11EdgeS000G039082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F01AtanSeries.lo = N3.frac (67031606140582285062266335515367304299817823541385938215999673781923684026700008310373261677516823958400138146733999319375516329585388599705311351469858775) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aaa0cfb652609b6b
  have hBridge5 : q11EdgeS000G039082F01AtanSeries.hi = N3.frac (67031606144015370107417698811302565293435259043100701902938571207382484204921300739762889077822028813263178488623744246859095301222032178402060699898126377) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ffa60cd4e20bb09
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (67031606140582285062266335515367304299817823541385938215999673781923684026700008310373261677516823958400138146733999319375516329585388599705311351469858775 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (67031606140582285062266335515367304299817823541385938215999673781923684026700008310373261677516823958400138146733999319375516329585388599705311351469858775 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G039082F01AtanSeries.lo) = N3.frac (67031606140582285062266335515367304299817823541385938215999673781923684026700008310373261677516823958400138146733999319375516329585388599705311351469858775) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (67031606144015370107417698811302565293435259043100701902938571207382484204921300739762889077822028813263178488623744246859095301222032178402060699898126377 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (67031606144015370107417698811302565293435259043100701902938571207382484204921300739762889077822028813263178488623744246859095301222032178402060699898126377 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G039082F01AtanSeries.hi) = N3.frac (67031606144015370107417698811302565293435259043100701902938571207382484204921300739762889077822028813263178488623744246859095301222032178402060699898126377) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G039082F01AtanShifted.lo = N3.frac (67031606140582285062266335515367304299817823541385938215999673781923684026700008310373261677516823958400138146733999319375516329585388599705311351469858775) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a8536b2b8150ab50
  have hBridge17 : q11EdgeS000G039082F01AtanShifted.hi = N3.frac (67031606144015370107417698811302565293435259043100701902938571207382484204921300739762889077822028813263178488623744246859095301222032178402060699898126377) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d0dd80fadcf92c52
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (67031606140582285062266335515367304299817823541385938215999673781923684026700008310373261677516823958400138146733999319375516329585388599705311351469858775 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (67031606140582285062266335515367304299817823541385938215999673781923684026700008310373261677516823958400138146733999319375516329585388599705311351469858775 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G039082F01AtanSeries.lo) = q11EdgeS000G039082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (67031606144015370107417698811302565293435259043100701902938571207382484204921300739762889077822028813263178488623744246859095301222032178402060699898126377 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (67031606144015370107417698811302565293435259043100701902938571207382484204921300739762889077822028813263178488623744246859095301222032178402060699898126377 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G039082F01AtanSeries.hi) = q11EdgeS000G039082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G039082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_235a00ef92505bfd : q11EdgeS000G039082F01AtanPositive.lo = N3.frac (559070575365245041271749712936614936798143343098017930690415735666352034308086616738132499078116334263546570679361977379051168809554041313726091854727487499592985100882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b8839c1afd80e356 : q11EdgeS000G039082F01AtanPositive.hi = N3.frac (559070575365572445776909562859493061029678747697026058072200510777440983646888236693949110539590125501990594165443935203817125247572073800996337772765881642301874059931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F01AtanPositive_exact : atanP q11EdgeS000G039082F01AtanMagnitude = q11EdgeS000G039082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G039082F01AtanMagnitude q11EdgeS000G039082F01AtanReduced q11EdgeS000G039082F01AtanShifted q11EdgeS000G039082F01AtanPositive
    q11EdgeS000G039082F01AtanReduced_exact q11EdgeS000G039082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F01AtanMagnitude = N3.frac (19538198395286125146301) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (1 : Int) * 346996749850000000000 < (19538198395286125146301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19191201645436125146300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G039082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G039082F01AtanShifted.lo = N3.frac (67031606140582285062266335515367304299817823541385938215999673781923684026700008310373261677516823958400138146733999319375516329585388599705311351469858775) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a8536b2b8150ab50
  have hBridge24 : q11EdgeS000G039082F01AtanShifted.hi = N3.frac (67031606144015370107417698811302565293435259043100701902938571207382484204921300739762889077822028813263178488623744246859095301222032178402060699898126377) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d0dd80fadcf92c52
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (67031606144015370107417698811302565293435259043100701902938571207382484204921300739762889077822028813263178488623744246859095301222032178402060699898126377 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (559070575365245041271749712936614936798143343098017930690415735666352034308086616738132499078116334263546570679361977379051168809554041313726091854727487499592985100882471 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082F01AtanShifted.hi) = N3.frac (559070575365245041271749712936614936798143343098017930690415735666352034308086616738132499078116334263546570679361977379051168809554041313726091854727487499592985100882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (67031606140582285062266335515367304299817823541385938215999673781923684026700008310373261677516823958400138146733999319375516329585388599705311351469858775 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (559070575365572445776909562859493061029678747697026058072200510777440983646888236693949110539590125501990594165443935203817125247572073800996337772765881642301874059931097 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082F01AtanShifted.lo) = N3.frac (559070575365572445776909562859493061029678747697026058072200510777440983646888236693949110539590125501990594165443935203817125247572073800996337772765881642301874059931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G039082F01AtanPositive.lo = N3.frac (559070575365245041271749712936614936798143343098017930690415735666352034308086616738132499078116334263546570679361977379051168809554041313726091854727487499592985100882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_235a00ef92505bfd
  have hBridge46 : q11EdgeS000G039082F01AtanPositive.hi = N3.frac (559070575365572445776909562859493061029678747697026058072200510777440983646888236693949110539590125501990594165443935203817125247572073800996337772765881642301874059931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8839c1afd80e356
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (559070575365245041271749712936614936798143343098017930690415735666352034308086616738132499078116334263546570679361977379051168809554041313726091854727487499592985100882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (559070575365245041271749712936614936798143343098017930690415735666352034308086616738132499078116334263546570679361977379051168809554041313726091854727487499592985100882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082F01AtanShifted.hi) = q11EdgeS000G039082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (559070575365572445776909562859493061029678747697026058072200510777440983646888236693949110539590125501990594165443935203817125247572073800996337772765881642301874059931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (559070575365572445776909562859493061029678747697026058072200510777440983646888236693949110539590125501990594165443935203817125247572073800996337772765881642301874059931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082F01AtanShifted.lo) = q11EdgeS000G039082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G039082F01AtanValue_exact : atanI q11EdgeS000G039082F01AtanArgument = q11EdgeS000G039082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G039082F01AtanArgument q11EdgeS000G039082F01AtanMagnitude q11EdgeS000G039082F01AtanPositive q11EdgeS000G039082F01AtanValue
    q11EdgeS000G039082F01AtanMagnitude_exact q11EdgeS000G039082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F01AtanArgument = N3.frac (19538198395286125146301) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (0 : Int) * 346996749850000000000 ≤ (19538198395286125146301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19538198395286125146301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G039082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082F01AtanPositive.lo = N3.frac (559070575365245041271749712936614936798143343098017930690415735666352034308086616738132499078116334263546570679361977379051168809554041313726091854727487499592985100882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_235a00ef92505bfd
  have hBridge10 : q11EdgeS000G039082F01AtanPositive.hi = N3.frac (559070575365572445776909562859493061029678747697026058072200510777440983646888236693949110539590125501990594165443935203817125247572073800996337772765881642301874059931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8839c1afd80e356
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1707583645397 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (559070575365245041271749712936614936798143343098017930690415735666352034308086616738132499078116334263546570679361977379051168809554041313726091854727487499592985100882471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 180772996898008824737349569396283353755443101864568587147246716274822364776510019643633030448272949639782224259130136888286438264746907888090095784520785742201263275114496 rfl
  have hInt13 : (559070575365245041271749712936614936798143343098017930690415735666352034308086616738132499078116334263546570679361977379051168809554041313726091854727487499592985100882471 : Int) * 1099511627776 < ((1707583645397 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 179212061531389882622865591476761577425217642676471094108307140355769302359839016793664091887714239712907450268521092112226724140305356589661817118954414257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G039082F01AtanPositive.lo) = N3.frac (1707583645397) 1099511627776 := root129_rdn_cert (1707583645397 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1707583645399 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (559070575365572445776909562859493061029678747697026058072200510777440983646888236693949110539590125501990594165443935203817125247572073800996337772765881642301874059931097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 180772998878112497160728845200280245004965049923264000379194775075598772405808650551922424655880972927840078184875837282487027179052731564552407595960127210190240871350271 rfl
  have hInt17 : (559070575365572445776909562859493061029678747697026058072200510777440983646888236693949110539590125501990594165443935203817125247572073800996337772765881642301874059931097 : Int) * 1099511627776 ≤ (1707583645399 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 179212059551286210199486315672764686175695694617775680876359081554992894730540385885374697680106216424849596342775391718026135225999532913199505307515072789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G039082F01AtanPositive.hi) = N3.frac (1707583645399) 1099511627776 := root129_rup_cert (1707583645399 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G039082F01AtanValue.lo = N3.frac (1707583645397) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G039082F01AtanValue.hi = N3.frac (1707583645399) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1707583645397 : Int) * 1099511627776 = (1707583645397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G039082F01AtanPositive.lo) = q11EdgeS000G039082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1707583645399 : Int) * 1099511627776 = (1707583645399 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G039082F01AtanPositive.hi) = q11EdgeS000G039082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G039082F01 : EV := ⟨⟨((836522075551 : Rat) / 549755813888), ((1673044151107 : Rat) / 1099511627776)⟩, ⟨((748862645099 : Rat) / 549755813888), ((1497725290199 : Rat) / 1099511627776)⟩, ⟨((1707583645397 : Rat) / 1099511627776), ((1707583645399 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G039082F01AtU_exact : edge q11EdgeS000G039082F01U q11EdgeS000G039082Y = q11EdgeS000G039082F01 := by
  refine q11Edge082_exact q11EdgeS000G039082F01U q11EdgeS000G039082Y q11EdgeS000G039082F01LogArgument q11EdgeS000G039082F01AtanArgument q11EdgeS000G039082F01LogValue q11EdgeS000G039082F01AtanValue q11EdgeS000G039082F01
    q11EdgeS000G039082F01LogArgument_exact q11EdgeS000G039082F01AtanArgument_exact q11EdgeS000G039082F01LogValue_exact q11EdgeS000G039082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F01U = N3.frac (19538198395286125146301) (5004592084224422245000) := rfl
  have hBridge5 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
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
  have hInt17 : 0 < (5004592084224422245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5004592084224422244999 rfl
  have hInt18 : (0 : Int) * 5004592084224422245000 ≤ (19538198395286125146301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19538198395286125146301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G039082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000918416844884449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000918416844884448 rfl
  have hInt22 : (0 : Int) * 1000918416844884449 ≤ (69399349970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69399349970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G039082F01LogValue.lo = N3.frac (748862645099) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G039082F01LogValue.hi = N3.frac (1497725290199) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (748862645099 : Int) * (549755813888 : Int) = (748862645099 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F01LogValue.lo) = N3.frac (748862645099) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1497725290199 : Int) * (1099511627776 : Int) = (1497725290199 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F01LogValue.hi) = N3.frac (1497725290199) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G039082F01AtanValue.lo = N3.frac (1707583645397) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G039082F01AtanValue.hi = N3.frac (1707583645399) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((748862645099 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (199106831211 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F01LogValue.lo) - (1 : Rat)) = N3.frac (199106831211) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19538198395286125146301 : Int) * (199106831211 : Int) * (2751303594440239496546547138560000 : Int) = (3890188770057265577554775888000511 : Int) * 5004592084224422245000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F01LogValue.lo) - (1 : Rat))) = N3.frac (3890188770057265577554775888000511) (2751303594440239496546547138560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (69399349970000000 : Int) * (1707583645397 : Int) * (8597823732625748426707959808 : Int) = (925821836015271738969453125 : Int) * 1000918416844884449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G039082Y * q11EdgeS000G039082F01AtanValue.lo) = N3.frac (925821836015271738969453125) (8597823732625748426707959808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3890188770057265577554775888000511 : Int) * 8597823732625748426707959808 + (925821836015271738969453125 : Int) * 2751303594440239496546547138560000) * (2751303594440239496546547138560000 : Int) = (4186451757582152534025000888000511 : Int) * 2751303594440239496546547138560000 * 8597823732625748426707959808 := rfl
  have hBridge57 : ((q11EdgeS000G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F01AtanValue.lo)) = N3.frac (4186451757582152534025000888000511) (2751303594440239496546547138560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1497725290199 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398213662423 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F01LogValue.hi) - (1 : Rat)) = N3.frac (398213662423) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5502607188880478993093094277120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19538198395286125146301 : Int) * (398213662423 : Int) * (5502607188880478993093094277120000 : Int) = (7780377540134069353504837901147323 : Int) * 5004592084224422245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F01LogValue.hi) - (1 : Rat))) = N3.frac (7780377540134069353504837901147323) (5502607188880478993093094277120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (69399349970000000 : Int) * (1707583645399 : Int) * (8597823732625748426707959808 : Int) = (925821836016356103812734375 : Int) * 1000918416844884449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G039082Y * q11EdgeS000G039082F01AtanValue.hi) = N3.frac (925821836016356103812734375) (8597823732625748426707959808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5502607188880478993093094277120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5502607188880478993093094277120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7780377540134069353504837901147323 : Int) * 8597823732625748426707959808 + (925821836016356103812734375 : Int) * 5502607188880478993093094277120000) * (5502607188880478993093094277120000 : Int) = (8372903515184537259944987901147323 : Int) * 5502607188880478993093094277120000 * 8597823732625748426707959808 := rfl
  have hBridge77 : ((q11EdgeS000G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F01AtanValue.hi)) = N3.frac (8372903515184537259944987901147323) (5502607188880478993093094277120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2751303594440239496546547138560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1673044151102 : Int) * 2751303594440239496546547138560000 ≤ (4186451757582152534025000888000511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 696907362462133383944944836673536 rfl
  have hInt80 : (4186451757582152534025000888000511 : Int) * 1099511627776 < ((1673044151102 : Int)+1) * 2751303594440239496546547138560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2054396231978106112601602301886463 rfl
  have hBridge81 : (rdn ((q11EdgeS000G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F01AtanValue.lo))) = N3.frac (1673044151102) 1099511627776 := root129_rdn_cert (1673044151102 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5502607188880478993093094277120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1673044151107 : Int)-1) * 5502607188880478993093094277120000 < (8372903515184537259944987901147323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1628916213334939308061771220123647 rfl
  have hInt84 : (8372903515184537259944987901147323 : Int) * 1099511627776 ≤ (1673044151107 : Int) * 5502607188880478993093094277120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3873690975545539685031323056996352 rfl
  have hBridge85 : (rup ((q11EdgeS000G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F01AtanValue.hi))) = N3.frac (1673044151107) 1099511627776 := root129_rup_cert (1673044151107 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G039082F01.g.lo = N3.frac (836522075551) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1673044151102 : Int) * 549755813888 = (836522075551 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F01AtanValue.lo))) = q11EdgeS000G039082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G039082F01.g.hi = N3.frac (1673044151107) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1673044151107 : Int) * 1099511627776 = (1673044151107 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F01AtanValue.hi))) = q11EdgeS000G039082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G039082F01.l.lo = N3.frac (748862645099) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748862645099 : Int) * 549755813888 = (748862645099 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F01LogValue.lo) = q11EdgeS000G039082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G039082F01.l.hi = N3.frac (1497725290199) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1497725290199 : Int) * 1099511627776 = (1497725290199 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F01LogValue.hi) = q11EdgeS000G039082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G039082F01.a.lo = N3.frac (1707583645397) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1707583645397 : Int) * 1099511627776 = (1707583645397 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G039082F01AtanValue.lo = q11EdgeS000G039082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G039082F01.a.hi = N3.frac (1707583645399) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1707583645399 : Int) * 1099511627776 = (1707583645399 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G039082F01AtanValue.hi = q11EdgeS000G039082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G039082F01_exact : edge (q11EdgeS000G039082X + frequencyEdge 1) q11EdgeS000G039082Y = q11EdgeS000G039082F01 := by
  rw [q11EdgeS000G039082F01U_exact]
  exact q11EdgeS000G039082F01AtU_exact

end Li2Lean.P0.Q11Data
end
