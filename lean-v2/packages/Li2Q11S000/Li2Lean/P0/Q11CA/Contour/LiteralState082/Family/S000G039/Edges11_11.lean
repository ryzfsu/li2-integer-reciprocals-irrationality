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
def q11EdgeS000G039082F02U : Rat := ((24542790479510547391301 : Rat) / 5004592084224422245000)
def q11EdgeS000G039082F02LogArgument : Rat := ((602468971265560028224884099085122256410472601 : Rat) / 25045941929481746637651382504050840025000000)
def q11EdgeS000G039082F02AtanArgument : Rat := ((24542790479510547391301 : Rat) / 346996749850000000000)
theorem q11EdgeS000G039082F02U_exact : q11EdgeS000G039082X + frequencyEdge 2 = q11EdgeS000G039082F02U := by
  have hBridge1 : q11EdgeS000G039082X = N3.frac (12031310268949491778801) (5004592084224422245000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031310268949491778801 : Int) * 2 + (5 : Int) * 5004592084224422245000) * (5004592084224422245000 : Int) = (24542790479510547391301 : Int) * 5004592084224422245000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G039082X + frequencyEdge 2) = N3.frac (24542790479510547391301) (5004592084224422245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G039082F02U = N3.frac (24542790479510547391301) (5004592084224422245000) := rfl
  have hInt9 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24542790479510547391301 : Int) * 5004592084224422245000 = (24542790479510547391301 : Int) * 5004592084224422245000 := rfl
  have hBridge12 : (q11EdgeS000G039082X + frequencyEdge 2) = q11EdgeS000G039082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G039082F02LogArgument_exact : q11EdgeS000G039082F02U ^ 2 + q11EdgeS000G039082Y ^ 2 = q11EdgeS000G039082F02LogArgument := by
  have hBridge1 : q11EdgeS000G039082F02U = N3.frac (24542790479510547391301) (5004592084224422245000) := rfl
  have hInt2 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24542790479510547391301 : Int) * (24542790479510547391301 : Int) * (25045941929481746637651382504050840025000000 : Int) = (602348564521153564749861599085122256410472601 : Int) * 5004592084224422245000 * 5004592084224422245000 := rfl
  have hBridge6 : (q11EdgeS000G039082F02U * q11EdgeS000G039082F02U) = N3.frac (602348564521153564749861599085122256410472601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F02U ^ 2) = (q11EdgeS000G039082F02U * q11EdgeS000G039082F02U) := pow_two q11EdgeS000G039082F02U
  have hBridge8 : (q11EdgeS000G039082F02U ^ 2) = N3.frac (602348564521153564749861599085122256410472601) (25045941929481746637651382504050840025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((602348564521153564749861599085122256410472601 : Int) * 1001837677179269865506055300162033601 + (4816269776258539000900000000000000 : Int) * 25045941929481746637651382504050840025000000) * (25045941929481746637651382504050840025000000 : Int) = (602468971265560028224884099085122256410472601 : Int) * 25045941929481746637651382504050840025000000 * 1001837677179269865506055300162033601 := rfl
  have hBridge21 : ((q11EdgeS000G039082F02U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = N3.frac (602468971265560028224884099085122256410472601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G039082F02LogArgument = N3.frac (602468971265560028224884099085122256410472601) (25045941929481746637651382504050840025000000) := rfl
  have hInt23 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (602468971265560028224884099085122256410472601 : Int) * 25045941929481746637651382504050840025000000 = (602468971265560028224884099085122256410472601 : Int) * 25045941929481746637651382504050840025000000 := rfl
  have hBridge26 : ((q11EdgeS000G039082F02U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = q11EdgeS000G039082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G039082F02AtanArgument_exact : q11EdgeS000G039082F02U / q11EdgeS000G039082Y = q11EdgeS000G039082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G039082F02U = N3.frac (24542790479510547391301) (5004592084224422245000) := rfl
  have hBridge2 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69399349970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24542790479510547391301 : Int) * 1000918416844884449 * (346996749850000000000 : Int) = (24542790479510547391301 : Int) * 5004592084224422245000 * (69399349970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G039082F02U / q11EdgeS000G039082Y) = N3.frac (24542790479510547391301) (346996749850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G039082F02AtanArgument = N3.frac (24542790479510547391301) (346996749850000000000) := rfl
  have hInt10 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24542790479510547391301 : Int) * 346996749850000000000 = (24542790479510547391301 : Int) * 346996749850000000000 := rfl
  have hBridge13 : (q11EdgeS000G039082F02U / q11EdgeS000G039082Y) = q11EdgeS000G039082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G039082F02LogK : Int := 5
def q11EdgeS000G039082F02LogDown : Rat := ((413254096927 : Rat) / 549755813888)
def q11EdgeS000G039082F02LogUp : Rat := ((826508193855 : Rat) / 1099511627776)
def q11EdgeS000G039082F02LogY : Rat := ((-136501716961 : Rat) / 963009910815)
theorem q11EdgeS000G039082F02LogK_exact : logRed q11EdgeS000G039082F02LogArgument = q11EdgeS000G039082F02LogK := by
  have hBridge1 : q11EdgeS000G039082F02LogArgument = N3.frac (602468971265560028224884099085122256410472601) (25045941929481746637651382504050840025000000) := rfl
  have hInt2 : (25045941929481746637651382504050840025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6383839808462807672436857775475500639287401 : Int) * 602468971265560028224884099085122256410472601 + (-153560421602730303652099337549168433372083131 : Int) * 25045941929481746637651382504050840025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G039082F02LogArgument.num = (602468971265560028224884099085122256410472601 : Int) ∧ q11EdgeS000G039082F02LogArgument.den = (25045941929481746637651382504050840025000000 : Nat) := N3.canonical hInt2 (6383839808462807672436857775475500639287401) (-153560421602730303652099337549168433372083131) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 602468971265560028224884099085122256410472601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (602468971265560028224884099085122256410472601 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 602468971265560028224884099085122256410472601 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (602468971265560028224884099085122256410472601 : Int) * 1 * (400735070871707946202422120064813440400000000 : Int) = (602468971265560028224884099085122256410472601 : Int) * 25045941929481746637651382504050840025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G039082F02LogArgument / pow2z (4 : Int)) = N3.frac (602468971265560028224884099085122256410472601) (400735070871707946202422120064813440400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (400735070871707946202422120064813440400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400735070871707946202422120064813440399999999 rfl
  have hInt41 : (4 : Int) * 400735070871707946202422120064813440400000000 < (602468971265560028224884099085122256410472601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204466630309848299864963816996113007631417802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G039082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G039082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G039082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 602468971265560028224884099085122256410472601 : Int) - (Nat.log2 25045941929481746637651382504050840025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G039082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G039082F02LogDown_exact : rdn (q11EdgeS000G039082F02LogArgument / pow2z q11EdgeS000G039082F02LogK) = q11EdgeS000G039082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G039082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G039082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F02LogArgument = N3.frac (602468971265560028224884099085122256410472601) (25045941929481746637651382504050840025000000) := rfl
  have hInt10 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (801470141743415892404844240129626880800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602468971265560028224884099085122256410472601 : Int) * 1 * (801470141743415892404844240129626880800000000 : Int) = (602468971265560028224884099085122256410472601 : Int) * 25045941929481746637651382504050840025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F02LogArgument / pow2z q11EdgeS000G039082F02LogK) = N3.frac (602468971265560028224884099085122256410472601) (801470141743415892404844240129626880800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (801470141743415892404844240129626880800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826508193854 : Int) * 801470141743415892404844240129626880800000000 ≤ (602468971265560028224884099085122256410472601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 468037473895410104289064444909029735758565376 rfl
  have hInt18 : (602468971265560028224884099085122256410472601 : Int) * 1099511627776 < ((826508193854 : Int)+1) * 801470141743415892404844240129626880800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 333432667848005788115779795220597145041434623 rfl
  have hBridge19 : (rdn (q11EdgeS000G039082F02LogArgument / pow2z q11EdgeS000G039082F02LogK)) = N3.frac (826508193854) 1099511627776 := root129_rdn_cert (826508193854 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082F02LogDown = N3.frac (413254096927) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826508193854 : Int) * 549755813888 = (413254096927 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G039082F02LogArgument / pow2z q11EdgeS000G039082F02LogK)) = q11EdgeS000G039082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082F02LogUp_exact : rup (q11EdgeS000G039082F02LogArgument / pow2z q11EdgeS000G039082F02LogK) = q11EdgeS000G039082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G039082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G039082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F02LogArgument = N3.frac (602468971265560028224884099085122256410472601) (25045941929481746637651382504050840025000000) := rfl
  have hInt10 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (801470141743415892404844240129626880800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602468971265560028224884099085122256410472601 : Int) * 1 * (801470141743415892404844240129626880800000000 : Int) = (602468971265560028224884099085122256410472601 : Int) * 25045941929481746637651382504050840025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F02LogArgument / pow2z q11EdgeS000G039082F02LogK) = N3.frac (602468971265560028224884099085122256410472601) (801470141743415892404844240129626880800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (801470141743415892404844240129626880800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826508193855 : Int)-1) * 801470141743415892404844240129626880800000000 < (602468971265560028224884099085122256410472601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468037473895410104289064444909029735758565375 rfl
  have hInt18 : (602468971265560028224884099085122256410472601 : Int) * 1099511627776 ≤ (826508193855 : Int) * 801470141743415892404844240129626880800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 333432667848005788115779795220597145041434624 rfl
  have hBridge19 : (rup (q11EdgeS000G039082F02LogArgument / pow2z q11EdgeS000G039082F02LogK)) = N3.frac (826508193855) 1099511627776 := root129_rup_cert (826508193855 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082F02LogUp = N3.frac (826508193855) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826508193855 : Int) * 1099511627776 = (826508193855 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G039082F02LogArgument / pow2z q11EdgeS000G039082F02LogK)) = q11EdgeS000G039082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082F02LogY_exact : logCoordinate q11EdgeS000G039082F02LogDown = q11EdgeS000G039082F02LogY := by
  have hBridge1 : q11EdgeS000G039082F02LogDown = N3.frac (413254096927) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((413254096927 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-136501716961 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G039082F02LogDown - (1 : Rat)) = N3.frac (-136501716961) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((413254096927 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (963009910815 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G039082F02LogDown + (1 : Rat)) = N3.frac (963009910815) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-136501716961 : Int) * 549755813888 * (963009910815 : Int) = (-136501716961 : Int) * 549755813888 * (963009910815 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G039082F02LogDown - (1 : Rat)) / (q11EdgeS000G039082F02LogDown + (1 : Rat))) = N3.frac (-136501716961) (963009910815) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G039082F02LogDown = ((q11EdgeS000G039082F02LogDown - (1 : Rat)) / (q11EdgeS000G039082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G039082F02LogDown = N3.frac (-136501716961) (963009910815) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G039082F02LogY = N3.frac (-136501716961) (963009910815) := rfl
  have hInt23 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-136501716961 : Int) * 963009910815 = (-136501716961 : Int) * 963009910815 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G039082F02LogDown = q11EdgeS000G039082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G039082F02LogH0 : Rat := ((17726019998645332086611796985498945712197173868322822279441217688981071232609250750694681895935096693483666545619597173044 : Rat) / 17606662417449851524480106196396559503695403605733111804371697226061760922023012710704846495020357136125408411902255859375)
def q11EdgeS000G039082F02LogH1 : Rat := ((6405805985905916390641069426024492209837773941666200947839305612754358029506748149131915776616389 : Rat) / 18985215185580784439135590647749140007176201013012794581411844692233513278806972722244431030859375)
def q11EdgeS000G039082F02LogH2 : Rat := ((4154032761054974364587585105648666824046352908983482767173497620841479584 : Rat) / 20471704806788310429583351448843224296005083422115271789032004582909859375)
def q11EdgeS000G039082F02LogH3 : Rat := ((3203601178749577738083332237219910984103211405629 : Rat) / 22074582436894251113367103335917199112274549499375)
def q11EdgeS000G039082F02LogH4 : Rat := ((384035682970620940343932 : Rat) / 3400422990535685597868825)
def q11EdgeS000G039082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082F02LogP1 : Rat := ((18632718733300955075521 : Rat) / 927388088327914253964225)
def q11EdgeS000G039082F02LogP2 : Rat := ((347178207394304347835993706827267850813421441 : Rat) / 860048666372503290131185844256514251127579850625)
def q11EdgeS000G039082F02LogP3 : Rat := ((6468873888709698783052666218498783818020168100888202864056555645761 : Rat) / 797598888576167938814935770734151595948250003459036563209039139593890625)
def q11EdgeS000G039082F02LogP4 : Rat := ((120532707689522602143485169121517337340450356116427563855314760992358005941598140678516481 : Rat) / 739683708529121471654633401860356104175696143364134853821240702294812205667804132035497312890625)
def q11EdgeS000G039082F02LogP5 : Rat := ((2245852040542055866931272956746698260398799456552487068297647850502528990962222148360586001321274682721598161601 : Rat) / 685973860420124085369354786872593227416704036587004356014481710106302373585312183533955058247546381926963964100087890625)
def q11EdgeS000G039082F02LogP6 : Rat := ((41846329388030140396573211221919405791645590226241465409234321027835549887532036249342323518794316558552813117283777860075443717269121 : Rat) / 636163987057938358932059110776216083020293069465737843957325146034793137318878691124263647151754083055408343262854648477997841173049824462890625)
theorem q11EdgeS000G039082F02LogH6_exact : hsum (q11EdgeS000G039082F02LogY ^ 2) 6 0 = q11EdgeS000G039082F02LogH6 := by
  have hBridge1 : q11EdgeS000G039082F02LogY = N3.frac (-136501716961) (963009910815) := rfl
  have hInt2 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136501716961 : Int) * (-136501716961 : Int) * (927388088327914253964225 : Int) = (18632718733300955075521 : Int) * 963009910815 * 963009910815 := rfl
  have hBridge6 : (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) = N3.frac (18632718733300955075521) (927388088327914253964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F02LogY ^ 2) = (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) := pow_two q11EdgeS000G039082F02LogY
  have hBridge8 : (q11EdgeS000G039082F02LogY ^ 2) = N3.frac (18632718733300955075521) (927388088327914253964225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G039082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G039082F02LogH5_exact : hsum (q11EdgeS000G039082F02LogY ^ 2) 5 1 = q11EdgeS000G039082F02LogH5 := by
  have hBridge1 : q11EdgeS000G039082F02LogY = N3.frac (-136501716961) (963009910815) := rfl
  have hInt2 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136501716961 : Int) * (-136501716961 : Int) * (927388088327914253964225 : Int) = (18632718733300955075521 : Int) * 963009910815 * 963009910815 := rfl
  have hBridge6 : (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) = N3.frac (18632718733300955075521) (927388088327914253964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F02LogY ^ 2) = (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) := pow_two q11EdgeS000G039082F02LogY
  have hBridge8 : (q11EdgeS000G039082F02LogY ^ 2) = N3.frac (18632718733300955075521) (927388088327914253964225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18632718733300955075521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 927388088327914253964225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G039082F02LogY ^ 2) * q11EdgeS000G039082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082F02LogY ^ 2) * q11EdgeS000G039082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082F02LogY ^ 2) * q11EdgeS000G039082F02LogH6)) = q11EdgeS000G039082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F02LogY ^ 2) 5 0 q11EdgeS000G039082F02LogH6 q11EdgeS000G039082F02LogH5 q11EdgeS000G039082F02LogH6_exact hBridge32
theorem q11EdgeS000G039082F02LogH4_exact : hsum (q11EdgeS000G039082F02LogY ^ 2) 4 2 = q11EdgeS000G039082F02LogH4 := by
  have hBridge1 : q11EdgeS000G039082F02LogY = N3.frac (-136501716961) (963009910815) := rfl
  have hInt2 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136501716961 : Int) * (-136501716961 : Int) * (927388088327914253964225 : Int) = (18632718733300955075521 : Int) * 963009910815 * 963009910815 := rfl
  have hBridge6 : (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) = N3.frac (18632718733300955075521) (927388088327914253964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F02LogY ^ 2) = (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) := pow_two q11EdgeS000G039082F02LogY
  have hBridge8 : (q11EdgeS000G039082F02LogY ^ 2) = N3.frac (18632718733300955075521) (927388088327914253964225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F02LogH4 = N3.frac (384035682970620940343932) (3400422990535685597868825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10201268971607056793606475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18632718733300955075521 : Int) * (1 : Int) * (10201268971607056793606475 : Int) = (18632718733300955075521 : Int) * 927388088327914253964225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G039082F02LogY ^ 2) * q11EdgeS000G039082F02LogH5) = N3.frac (18632718733300955075521) (10201268971607056793606475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10201268971607056793606475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3400422990535685597868825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10201268971607056793606475 + (18632718733300955075521 : Int) * 9) * (3400422990535685597868825 : Int) = (384035682970620940343932 : Int) * 9 * 10201268971607056793606475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082F02LogY ^ 2) * q11EdgeS000G039082F02LogH5)) = N3.frac (384035682970620940343932) (3400422990535685597868825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3400422990535685597868825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3400422990535685597868825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (384035682970620940343932 : Int) * 3400422990535685597868825 = (384035682970620940343932 : Int) * 3400422990535685597868825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082F02LogY ^ 2) * q11EdgeS000G039082F02LogH5)) = q11EdgeS000G039082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F02LogY ^ 2) 4 1 q11EdgeS000G039082F02LogH5 q11EdgeS000G039082F02LogH4 q11EdgeS000G039082F02LogH5_exact hBridge32
theorem q11EdgeS000G039082F02LogH3_exact : hsum (q11EdgeS000G039082F02LogY ^ 2) 3 3 = q11EdgeS000G039082F02LogH3 := by
  have hBridge1 : q11EdgeS000G039082F02LogY = N3.frac (-136501716961) (963009910815) := rfl
  have hInt2 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136501716961 : Int) * (-136501716961 : Int) * (927388088327914253964225 : Int) = (18632718733300955075521 : Int) * 963009910815 * 963009910815 := rfl
  have hBridge6 : (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) = N3.frac (18632718733300955075521) (927388088327914253964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F02LogY ^ 2) = (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) := pow_two q11EdgeS000G039082F02LogY
  have hBridge8 : (q11EdgeS000G039082F02LogY ^ 2) = N3.frac (18632718733300955075521) (927388088327914253964225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F02LogH3 = N3.frac (3203601178749577738083332237219910984103211405629) (22074582436894251113367103335917199112274549499375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F02LogH4 = N3.frac (384035682970620940343932) (3400422990535685597868825) := rfl
  have hInt19 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3400422990535685597868825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3153511776699178730481014762273885587467792785625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18632718733300955075521 : Int) * (384035682970620940343932 : Int) * (3153511776699178730481014762273885587467792785625 : Int) = (7155628864342715371759639278003628090774088572 : Int) * 927388088327914253964225 * 3400422990535685597868825 := rfl
  have hBridge23 : ((q11EdgeS000G039082F02LogY ^ 2) * q11EdgeS000G039082F02LogH4) = N3.frac (7155628864342715371759639278003628090774088572) (3153511776699178730481014762273885587467792785625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3153511776699178730481014762273885587467792785625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22074582436894251113367103335917199112274549499375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3153511776699178730481014762273885587467792785625 + (7155628864342715371759639278003628090774088572 : Int) * 7) * (22074582436894251113367103335917199112274549499375 : Int) = (3203601178749577738083332237219910984103211405629 : Int) * 7 * 3153511776699178730481014762273885587467792785625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082F02LogY ^ 2) * q11EdgeS000G039082F02LogH4)) = N3.frac (3203601178749577738083332237219910984103211405629) (22074582436894251113367103335917199112274549499375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22074582436894251113367103335917199112274549499375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22074582436894251113367103335917199112274549499375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3203601178749577738083332237219910984103211405629 : Int) * 22074582436894251113367103335917199112274549499375 = (3203601178749577738083332237219910984103211405629 : Int) * 22074582436894251113367103335917199112274549499375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082F02LogY ^ 2) * q11EdgeS000G039082F02LogH4)) = q11EdgeS000G039082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F02LogY ^ 2) 3 2 q11EdgeS000G039082F02LogH4 q11EdgeS000G039082F02LogH3 q11EdgeS000G039082F02LogH4_exact hBridge32
theorem q11EdgeS000G039082F02LogH2_exact : hsum (q11EdgeS000G039082F02LogY ^ 2) 2 4 = q11EdgeS000G039082F02LogH2 := by
  have hBridge1 : q11EdgeS000G039082F02LogY = N3.frac (-136501716961) (963009910815) := rfl
  have hInt2 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136501716961 : Int) * (-136501716961 : Int) * (927388088327914253964225 : Int) = (18632718733300955075521 : Int) * 963009910815 * 963009910815 := rfl
  have hBridge6 : (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) = N3.frac (18632718733300955075521) (927388088327914253964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F02LogY ^ 2) = (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) := pow_two q11EdgeS000G039082F02LogY
  have hBridge8 : (q11EdgeS000G039082F02LogY ^ 2) = N3.frac (18632718733300955075521) (927388088327914253964225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F02LogH2 = N3.frac (4154032761054974364587585105648666824046352908983482767173497620841479584) (20471704806788310429583351448843224296005083422115271789032004582909859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F02LogH3 = N3.frac (3203601178749577738083332237219910984103211405629) (22074582436894251113367103335917199112274549499375) := rfl
  have hInt19 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22074582436894251113367103335917199112274549499375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20471704806788310429583351448843224296005083422115271789032004582909859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18632718733300955075521 : Int) * (3203601178749577738083332237219910984103211405629 : Int) * (20471704806788310429583351448843224296005083422115271789032004582909859375 : Int) = (59691799697312278670914815880021964845336224560428409367096704259507709 : Int) * 927388088327914253964225 * 22074582436894251113367103335917199112274549499375 := rfl
  have hBridge23 : ((q11EdgeS000G039082F02LogY ^ 2) * q11EdgeS000G039082F02LogH3) = N3.frac (59691799697312278670914815880021964845336224560428409367096704259507709) (20471704806788310429583351448843224296005083422115271789032004582909859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20471704806788310429583351448843224296005083422115271789032004582909859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20471704806788310429583351448843224296005083422115271789032004582909859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20471704806788310429583351448843224296005083422115271789032004582909859375 + (59691799697312278670914815880021964845336224560428409367096704259507709 : Int) * 5) * (20471704806788310429583351448843224296005083422115271789032004582909859375 : Int) = (4154032761054974364587585105648666824046352908983482767173497620841479584 : Int) * 5 * 20471704806788310429583351448843224296005083422115271789032004582909859375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082F02LogY ^ 2) * q11EdgeS000G039082F02LogH3)) = N3.frac (4154032761054974364587585105648666824046352908983482767173497620841479584) (20471704806788310429583351448843224296005083422115271789032004582909859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20471704806788310429583351448843224296005083422115271789032004582909859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20471704806788310429583351448843224296005083422115271789032004582909859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4154032761054974364587585105648666824046352908983482767173497620841479584 : Int) * 20471704806788310429583351448843224296005083422115271789032004582909859375 = (4154032761054974364587585105648666824046352908983482767173497620841479584 : Int) * 20471704806788310429583351448843224296005083422115271789032004582909859375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082F02LogY ^ 2) * q11EdgeS000G039082F02LogH3)) = q11EdgeS000G039082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F02LogY ^ 2) 2 3 q11EdgeS000G039082F02LogH3 q11EdgeS000G039082F02LogH2 q11EdgeS000G039082F02LogH3_exact hBridge32
theorem q11EdgeS000G039082F02LogH1_exact : hsum (q11EdgeS000G039082F02LogY ^ 2) 1 5 = q11EdgeS000G039082F02LogH1 := by
  have hBridge1 : q11EdgeS000G039082F02LogY = N3.frac (-136501716961) (963009910815) := rfl
  have hInt2 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136501716961 : Int) * (-136501716961 : Int) * (927388088327914253964225 : Int) = (18632718733300955075521 : Int) * 963009910815 * 963009910815 := rfl
  have hBridge6 : (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) = N3.frac (18632718733300955075521) (927388088327914253964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F02LogY ^ 2) = (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) := pow_two q11EdgeS000G039082F02LogY
  have hBridge8 : (q11EdgeS000G039082F02LogY ^ 2) = N3.frac (18632718733300955075521) (927388088327914253964225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F02LogH1 = N3.frac (6405805985905916390641069426024492209837773941666200947839305612754358029506748149131915776616389) (18985215185580784439135590647749140007176201013012794581411844692233513278806972722244431030859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F02LogH2 = N3.frac (4154032761054974364587585105648666824046352908983482767173497620841479584) (20471704806788310429583351448843224296005083422115271789032004582909859375) := rfl
  have hInt19 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20471704806788310429583351448843224296005083422115271789032004582909859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18985215185580784439135590647749140007176201013012794581411844692233513278806972722244431030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18632718733300955075521 : Int) * (4154032761054974364587585105648666824046352908983482767173497620841479584 : Int) * (18985215185580784439135590647749140007176201013012794581411844692233513278806972722244431030859375 : Int) = (77400924045654910929205876774778874112373603995269420702024048676520269904423908383772099663264 : Int) * 927388088327914253964225 * 20471704806788310429583351448843224296005083422115271789032004582909859375 := rfl
  have hBridge23 : ((q11EdgeS000G039082F02LogY ^ 2) * q11EdgeS000G039082F02LogH2) = N3.frac (77400924045654910929205876774778874112373603995269420702024048676520269904423908383772099663264) (18985215185580784439135590647749140007176201013012794581411844692233513278806972722244431030859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18985215185580784439135590647749140007176201013012794581411844692233513278806972722244431030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18985215185580784439135590647749140007176201013012794581411844692233513278806972722244431030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18985215185580784439135590647749140007176201013012794581411844692233513278806972722244431030859375 + (77400924045654910929205876774778874112373603995269420702024048676520269904423908383772099663264 : Int) * 3) * (18985215185580784439135590647749140007176201013012794581411844692233513278806972722244431030859375 : Int) = (6405805985905916390641069426024492209837773941666200947839305612754358029506748149131915776616389 : Int) * 3 * 18985215185580784439135590647749140007176201013012794581411844692233513278806972722244431030859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082F02LogY ^ 2) * q11EdgeS000G039082F02LogH2)) = N3.frac (6405805985905916390641069426024492209837773941666200947839305612754358029506748149131915776616389) (18985215185580784439135590647749140007176201013012794581411844692233513278806972722244431030859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18985215185580784439135590647749140007176201013012794581411844692233513278806972722244431030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18985215185580784439135590647749140007176201013012794581411844692233513278806972722244431030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6405805985905916390641069426024492209837773941666200947839305612754358029506748149131915776616389 : Int) * 18985215185580784439135590647749140007176201013012794581411844692233513278806972722244431030859375 = (6405805985905916390641069426024492209837773941666200947839305612754358029506748149131915776616389 : Int) * 18985215185580784439135590647749140007176201013012794581411844692233513278806972722244431030859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082F02LogY ^ 2) * q11EdgeS000G039082F02LogH2)) = q11EdgeS000G039082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F02LogY ^ 2) 1 4 q11EdgeS000G039082F02LogH2 q11EdgeS000G039082F02LogH1 q11EdgeS000G039082F02LogH2_exact hBridge32
theorem q11EdgeS000G039082F02LogH0_exact : hsum (q11EdgeS000G039082F02LogY ^ 2) 0 6 = q11EdgeS000G039082F02LogH0 := by
  have hBridge1 : q11EdgeS000G039082F02LogY = N3.frac (-136501716961) (963009910815) := rfl
  have hInt2 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136501716961 : Int) * (-136501716961 : Int) * (927388088327914253964225 : Int) = (18632718733300955075521 : Int) * 963009910815 * 963009910815 := rfl
  have hBridge6 : (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) = N3.frac (18632718733300955075521) (927388088327914253964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F02LogY ^ 2) = (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) := pow_two q11EdgeS000G039082F02LogY
  have hBridge8 : (q11EdgeS000G039082F02LogY ^ 2) = N3.frac (18632718733300955075521) (927388088327914253964225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F02LogH0 = N3.frac (17726019998645332086611796985498945712197173868322822279441217688981071232609250750694681895935096693483666545619597173044) (17606662417449851524480106196396559503695403605733111804371697226061760922023012710704846495020357136125408411902255859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F02LogH1 = N3.frac (6405805985905916390641069426024492209837773941666200947839305612754358029506748149131915776616389) (18985215185580784439135590647749140007176201013012794581411844692233513278806972722244431030859375) := rfl
  have hInt19 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18985215185580784439135590647749140007176201013012794581411844692233513278806972722244431030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17606662417449851524480106196396559503695403605733111804371697226061760922023012710704846495020357136125408411902255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18632718733300955075521 : Int) * (6405805985905916390641069426024492209837773941666200947839305612754358029506748149131915776616389 : Int) * (17606662417449851524480106196396559503695403605733111804371697226061760922023012710704846495020357136125408411902255859375 : Int) = (119357581195480562131690789102386208501770262589710475069520462919310310586238039989835400914739557358258133717341313669 : Int) * 927388088327914253964225 * 18985215185580784439135590647749140007176201013012794581411844692233513278806972722244431030859375 := rfl
  have hBridge23 : ((q11EdgeS000G039082F02LogY ^ 2) * q11EdgeS000G039082F02LogH1) = N3.frac (119357581195480562131690789102386208501770262589710475069520462919310310586238039989835400914739557358258133717341313669) (17606662417449851524480106196396559503695403605733111804371697226061760922023012710704846495020357136125408411902255859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17606662417449851524480106196396559503695403605733111804371697226061760922023012710704846495020357136125408411902255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17606662417449851524480106196396559503695403605733111804371697226061760922023012710704846495020357136125408411902255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17606662417449851524480106196396559503695403605733111804371697226061760922023012710704846495020357136125408411902255859375 + (119357581195480562131690789102386208501770262589710475069520462919310310586238039989835400914739557358258133717341313669 : Int) * 1) * (17606662417449851524480106196396559503695403605733111804371697226061760922023012710704846495020357136125408411902255859375 : Int) = (17726019998645332086611796985498945712197173868322822279441217688981071232609250750694681895935096693483666545619597173044 : Int) * 1 * 17606662417449851524480106196396559503695403605733111804371697226061760922023012710704846495020357136125408411902255859375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082F02LogY ^ 2) * q11EdgeS000G039082F02LogH1)) = N3.frac (17726019998645332086611796985498945712197173868322822279441217688981071232609250750694681895935096693483666545619597173044) (17606662417449851524480106196396559503695403605733111804371697226061760922023012710704846495020357136125408411902255859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17606662417449851524480106196396559503695403605733111804371697226061760922023012710704846495020357136125408411902255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17606662417449851524480106196396559503695403605733111804371697226061760922023012710704846495020357136125408411902255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17726019998645332086611796985498945712197173868322822279441217688981071232609250750694681895935096693483666545619597173044 : Int) * 17606662417449851524480106196396559503695403605733111804371697226061760922023012710704846495020357136125408411902255859375 = (17726019998645332086611796985498945712197173868322822279441217688981071232609250750694681895935096693483666545619597173044 : Int) * 17606662417449851524480106196396559503695403605733111804371697226061760922023012710704846495020357136125408411902255859375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082F02LogY ^ 2) * q11EdgeS000G039082F02LogH1)) = q11EdgeS000G039082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F02LogY ^ 2) 0 5 q11EdgeS000G039082F02LogH1 q11EdgeS000G039082F02LogH0 q11EdgeS000G039082F02LogH1_exact hBridge32
theorem q11EdgeS000G039082F02LogP0_exact : (q11EdgeS000G039082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G039082F02LogP0 := by
  have hBridge1 : q11EdgeS000G039082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G039082F02LogP1_exact : (q11EdgeS000G039082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G039082F02LogP1 := by
  have hBridge1 : q11EdgeS000G039082F02LogP1 = N3.frac (18632718733300955075521) (927388088327914253964225) := rfl
  have hBridge2 : q11EdgeS000G039082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082F02LogY = N3.frac (-136501716961) (963009910815) := rfl
  have hInt4 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136501716961 : Int) * (-136501716961 : Int) * (927388088327914253964225 : Int) = (18632718733300955075521 : Int) * 963009910815 * 963009910815 := rfl
  have hBridge8 : (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) = N3.frac (18632718733300955075521) (927388088327914253964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F02LogY ^ 2) = (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) := pow_two q11EdgeS000G039082F02LogY
  have hBridge10 : (q11EdgeS000G039082F02LogY ^ 2) = N3.frac (18632718733300955075521) (927388088327914253964225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18632718733300955075521 : Int) * (927388088327914253964225 : Int) = (18632718733300955075521 : Int) * 1 * 927388088327914253964225 := rfl
  have hBridge15 : (q11EdgeS000G039082F02LogP0 * (q11EdgeS000G039082F02LogY ^ 2)) = N3.frac (18632718733300955075521) (927388088327914253964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18632718733300955075521 : Int) * 927388088327914253964225 = (18632718733300955075521 : Int) * 927388088327914253964225 := rfl
  have hBridge19 : (q11EdgeS000G039082F02LogP0 * (q11EdgeS000G039082F02LogY ^ 2)) = q11EdgeS000G039082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F02LogY ^ 2) 0 q11EdgeS000G039082F02LogP0 q11EdgeS000G039082F02LogP1 q11EdgeS000G039082F02LogP0_exact hBridge19
theorem q11EdgeS000G039082F02LogP2_exact : (q11EdgeS000G039082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G039082F02LogP2 := by
  have hBridge1 : q11EdgeS000G039082F02LogP2 = N3.frac (347178207394304347835993706827267850813421441) (860048666372503290131185844256514251127579850625) := rfl
  have hBridge2 : q11EdgeS000G039082F02LogP1 = N3.frac (18632718733300955075521) (927388088327914253964225) := rfl
  have hBridge3 : q11EdgeS000G039082F02LogY = N3.frac (-136501716961) (963009910815) := rfl
  have hInt4 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136501716961 : Int) * (-136501716961 : Int) * (927388088327914253964225 : Int) = (18632718733300955075521 : Int) * 963009910815 * 963009910815 := rfl
  have hBridge8 : (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) = N3.frac (18632718733300955075521) (927388088327914253964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F02LogY ^ 2) = (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) := pow_two q11EdgeS000G039082F02LogY
  have hBridge10 : (q11EdgeS000G039082F02LogY ^ 2) = N3.frac (18632718733300955075521) (927388088327914253964225) := hBridge9.trans hBridge8
  have hInt11 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (860048666372503290131185844256514251127579850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18632718733300955075521 : Int) * (18632718733300955075521 : Int) * (860048666372503290131185844256514251127579850625 : Int) = (347178207394304347835993706827267850813421441 : Int) * 927388088327914253964225 * 927388088327914253964225 := rfl
  have hBridge15 : (q11EdgeS000G039082F02LogP1 * (q11EdgeS000G039082F02LogY ^ 2)) = N3.frac (347178207394304347835993706827267850813421441) (860048666372503290131185844256514251127579850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (860048666372503290131185844256514251127579850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (860048666372503290131185844256514251127579850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (347178207394304347835993706827267850813421441 : Int) * 860048666372503290131185844256514251127579850625 = (347178207394304347835993706827267850813421441 : Int) * 860048666372503290131185844256514251127579850625 := rfl
  have hBridge19 : (q11EdgeS000G039082F02LogP1 * (q11EdgeS000G039082F02LogY ^ 2)) = q11EdgeS000G039082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F02LogY ^ 2) 1 q11EdgeS000G039082F02LogP1 q11EdgeS000G039082F02LogP2 q11EdgeS000G039082F02LogP1_exact hBridge19
theorem q11EdgeS000G039082F02LogP3_exact : (q11EdgeS000G039082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G039082F02LogP3 := by
  have hBridge1 : q11EdgeS000G039082F02LogP3 = N3.frac (6468873888709698783052666218498783818020168100888202864056555645761) (797598888576167938814935770734151595948250003459036563209039139593890625) := rfl
  have hBridge2 : q11EdgeS000G039082F02LogP2 = N3.frac (347178207394304347835993706827267850813421441) (860048666372503290131185844256514251127579850625) := rfl
  have hBridge3 : q11EdgeS000G039082F02LogY = N3.frac (-136501716961) (963009910815) := rfl
  have hInt4 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136501716961 : Int) * (-136501716961 : Int) * (927388088327914253964225 : Int) = (18632718733300955075521 : Int) * 963009910815 * 963009910815 := rfl
  have hBridge8 : (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) = N3.frac (18632718733300955075521) (927388088327914253964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F02LogY ^ 2) = (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) := pow_two q11EdgeS000G039082F02LogY
  have hBridge10 : (q11EdgeS000G039082F02LogY ^ 2) = N3.frac (18632718733300955075521) (927388088327914253964225) := hBridge9.trans hBridge8
  have hInt11 : (860048666372503290131185844256514251127579850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (797598888576167938814935770734151595948250003459036563209039139593890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (347178207394304347835993706827267850813421441 : Int) * (18632718733300955075521 : Int) * (797598888576167938814935770734151595948250003459036563209039139593890625 : Int) = (6468873888709698783052666218498783818020168100888202864056555645761 : Int) * 860048666372503290131185844256514251127579850625 * 927388088327914253964225 := rfl
  have hBridge15 : (q11EdgeS000G039082F02LogP2 * (q11EdgeS000G039082F02LogY ^ 2)) = N3.frac (6468873888709698783052666218498783818020168100888202864056555645761) (797598888576167938814935770734151595948250003459036563209039139593890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (797598888576167938814935770734151595948250003459036563209039139593890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (797598888576167938814935770734151595948250003459036563209039139593890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6468873888709698783052666218498783818020168100888202864056555645761 : Int) * 797598888576167938814935770734151595948250003459036563209039139593890625 = (6468873888709698783052666218498783818020168100888202864056555645761 : Int) * 797598888576167938814935770734151595948250003459036563209039139593890625 := rfl
  have hBridge19 : (q11EdgeS000G039082F02LogP2 * (q11EdgeS000G039082F02LogY ^ 2)) = q11EdgeS000G039082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F02LogY ^ 2) 2 q11EdgeS000G039082F02LogP2 q11EdgeS000G039082F02LogP3 q11EdgeS000G039082F02LogP2_exact hBridge19
theorem q11EdgeS000G039082F02LogP4_exact : (q11EdgeS000G039082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G039082F02LogP4 := by
  have hBridge1 : q11EdgeS000G039082F02LogP4 = N3.frac (120532707689522602143485169121517337340450356116427563855314760992358005941598140678516481) (739683708529121471654633401860356104175696143364134853821240702294812205667804132035497312890625) := rfl
  have hBridge2 : q11EdgeS000G039082F02LogP3 = N3.frac (6468873888709698783052666218498783818020168100888202864056555645761) (797598888576167938814935770734151595948250003459036563209039139593890625) := rfl
  have hBridge3 : q11EdgeS000G039082F02LogY = N3.frac (-136501716961) (963009910815) := rfl
  have hInt4 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136501716961 : Int) * (-136501716961 : Int) * (927388088327914253964225 : Int) = (18632718733300955075521 : Int) * 963009910815 * 963009910815 := rfl
  have hBridge8 : (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) = N3.frac (18632718733300955075521) (927388088327914253964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F02LogY ^ 2) = (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) := pow_two q11EdgeS000G039082F02LogY
  have hBridge10 : (q11EdgeS000G039082F02LogY ^ 2) = N3.frac (18632718733300955075521) (927388088327914253964225) := hBridge9.trans hBridge8
  have hInt11 : (797598888576167938814935770734151595948250003459036563209039139593890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (739683708529121471654633401860356104175696143364134853821240702294812205667804132035497312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6468873888709698783052666218498783818020168100888202864056555645761 : Int) * (18632718733300955075521 : Int) * (739683708529121471654633401860356104175696143364134853821240702294812205667804132035497312890625 : Int) = (120532707689522602143485169121517337340450356116427563855314760992358005941598140678516481 : Int) * 797598888576167938814935770734151595948250003459036563209039139593890625 * 927388088327914253964225 := rfl
  have hBridge15 : (q11EdgeS000G039082F02LogP3 * (q11EdgeS000G039082F02LogY ^ 2)) = N3.frac (120532707689522602143485169121517337340450356116427563855314760992358005941598140678516481) (739683708529121471654633401860356104175696143364134853821240702294812205667804132035497312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (739683708529121471654633401860356104175696143364134853821240702294812205667804132035497312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (739683708529121471654633401860356104175696143364134853821240702294812205667804132035497312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120532707689522602143485169121517337340450356116427563855314760992358005941598140678516481 : Int) * 739683708529121471654633401860356104175696143364134853821240702294812205667804132035497312890625 = (120532707689522602143485169121517337340450356116427563855314760992358005941598140678516481 : Int) * 739683708529121471654633401860356104175696143364134853821240702294812205667804132035497312890625 := rfl
  have hBridge19 : (q11EdgeS000G039082F02LogP3 * (q11EdgeS000G039082F02LogY ^ 2)) = q11EdgeS000G039082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F02LogY ^ 2) 3 q11EdgeS000G039082F02LogP3 q11EdgeS000G039082F02LogP4 q11EdgeS000G039082F02LogP3_exact hBridge19
theorem q11EdgeS000G039082F02LogP5_exact : (q11EdgeS000G039082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G039082F02LogP5 := by
  have hBridge1 : q11EdgeS000G039082F02LogP5 = N3.frac (2245852040542055866931272956746698260398799456552487068297647850502528990962222148360586001321274682721598161601) (685973860420124085369354786872593227416704036587004356014481710106302373585312183533955058247546381926963964100087890625) := rfl
  have hBridge2 : q11EdgeS000G039082F02LogP4 = N3.frac (120532707689522602143485169121517337340450356116427563855314760992358005941598140678516481) (739683708529121471654633401860356104175696143364134853821240702294812205667804132035497312890625) := rfl
  have hBridge3 : q11EdgeS000G039082F02LogY = N3.frac (-136501716961) (963009910815) := rfl
  have hInt4 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136501716961 : Int) * (-136501716961 : Int) * (927388088327914253964225 : Int) = (18632718733300955075521 : Int) * 963009910815 * 963009910815 := rfl
  have hBridge8 : (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) = N3.frac (18632718733300955075521) (927388088327914253964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F02LogY ^ 2) = (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) := pow_two q11EdgeS000G039082F02LogY
  have hBridge10 : (q11EdgeS000G039082F02LogY ^ 2) = N3.frac (18632718733300955075521) (927388088327914253964225) := hBridge9.trans hBridge8
  have hInt11 : (739683708529121471654633401860356104175696143364134853821240702294812205667804132035497312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (685973860420124085369354786872593227416704036587004356014481710106302373585312183533955058247546381926963964100087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120532707689522602143485169121517337340450356116427563855314760992358005941598140678516481 : Int) * (18632718733300955075521 : Int) * (685973860420124085369354786872593227416704036587004356014481710106302373585312183533955058247546381926963964100087890625 : Int) = (2245852040542055866931272956746698260398799456552487068297647850502528990962222148360586001321274682721598161601 : Int) * 739683708529121471654633401860356104175696143364134853821240702294812205667804132035497312890625 * 927388088327914253964225 := rfl
  have hBridge15 : (q11EdgeS000G039082F02LogP4 * (q11EdgeS000G039082F02LogY ^ 2)) = N3.frac (2245852040542055866931272956746698260398799456552487068297647850502528990962222148360586001321274682721598161601) (685973860420124085369354786872593227416704036587004356014481710106302373585312183533955058247546381926963964100087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (685973860420124085369354786872593227416704036587004356014481710106302373585312183533955058247546381926963964100087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (685973860420124085369354786872593227416704036587004356014481710106302373585312183533955058247546381926963964100087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2245852040542055866931272956746698260398799456552487068297647850502528990962222148360586001321274682721598161601 : Int) * 685973860420124085369354786872593227416704036587004356014481710106302373585312183533955058247546381926963964100087890625 = (2245852040542055866931272956746698260398799456552487068297647850502528990962222148360586001321274682721598161601 : Int) * 685973860420124085369354786872593227416704036587004356014481710106302373585312183533955058247546381926963964100087890625 := rfl
  have hBridge19 : (q11EdgeS000G039082F02LogP4 * (q11EdgeS000G039082F02LogY ^ 2)) = q11EdgeS000G039082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F02LogY ^ 2) 4 q11EdgeS000G039082F02LogP4 q11EdgeS000G039082F02LogP5 q11EdgeS000G039082F02LogP4_exact hBridge19
theorem q11EdgeS000G039082F02LogP6_exact : (q11EdgeS000G039082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G039082F02LogP6 := by
  have hBridge1 : q11EdgeS000G039082F02LogP6 = N3.frac (41846329388030140396573211221919405791645590226241465409234321027835549887532036249342323518794316558552813117283777860075443717269121) (636163987057938358932059110776216083020293069465737843957325146034793137318878691124263647151754083055408343262854648477997841173049824462890625) := rfl
  have hBridge2 : q11EdgeS000G039082F02LogP5 = N3.frac (2245852040542055866931272956746698260398799456552487068297647850502528990962222148360586001321274682721598161601) (685973860420124085369354786872593227416704036587004356014481710106302373585312183533955058247546381926963964100087890625) := rfl
  have hBridge3 : q11EdgeS000G039082F02LogY = N3.frac (-136501716961) (963009910815) := rfl
  have hInt4 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136501716961 : Int) * (-136501716961 : Int) * (927388088327914253964225 : Int) = (18632718733300955075521 : Int) * 963009910815 * 963009910815 := rfl
  have hBridge8 : (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) = N3.frac (18632718733300955075521) (927388088327914253964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F02LogY ^ 2) = (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) := pow_two q11EdgeS000G039082F02LogY
  have hBridge10 : (q11EdgeS000G039082F02LogY ^ 2) = N3.frac (18632718733300955075521) (927388088327914253964225) := hBridge9.trans hBridge8
  have hInt11 : (685973860420124085369354786872593227416704036587004356014481710106302373585312183533955058247546381926963964100087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (636163987057938358932059110776216083020293069465737843957325146034793137318878691124263647151754083055408343262854648477997841173049824462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2245852040542055866931272956746698260398799456552487068297647850502528990962222148360586001321274682721598161601 : Int) * (18632718733300955075521 : Int) * (636163987057938358932059110776216083020293069465737843957325146034793137318878691124263647151754083055408343262854648477997841173049824462890625 : Int) = (41846329388030140396573211221919405791645590226241465409234321027835549887532036249342323518794316558552813117283777860075443717269121 : Int) * 685973860420124085369354786872593227416704036587004356014481710106302373585312183533955058247546381926963964100087890625 * 927388088327914253964225 := rfl
  have hBridge15 : (q11EdgeS000G039082F02LogP5 * (q11EdgeS000G039082F02LogY ^ 2)) = N3.frac (41846329388030140396573211221919405791645590226241465409234321027835549887532036249342323518794316558552813117283777860075443717269121) (636163987057938358932059110776216083020293069465737843957325146034793137318878691124263647151754083055408343262854648477997841173049824462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (636163987057938358932059110776216083020293069465737843957325146034793137318878691124263647151754083055408343262854648477997841173049824462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (636163987057938358932059110776216083020293069465737843957325146034793137318878691124263647151754083055408343262854648477997841173049824462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41846329388030140396573211221919405791645590226241465409234321027835549887532036249342323518794316558552813117283777860075443717269121 : Int) * 636163987057938358932059110776216083020293069465737843957325146034793137318878691124263647151754083055408343262854648477997841173049824462890625 = (41846329388030140396573211221919405791645590226241465409234321027835549887532036249342323518794316558552813117283777860075443717269121 : Int) * 636163987057938358932059110776216083020293069465737843957325146034793137318878691124263647151754083055408343262854648477997841173049824462890625 := rfl
  have hBridge19 : (q11EdgeS000G039082F02LogP5 * (q11EdgeS000G039082F02LogY ^ 2)) = q11EdgeS000G039082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F02LogY ^ 2) 5 q11EdgeS000G039082F02LogP5 q11EdgeS000G039082F02LogP6 q11EdgeS000G039082F02LogP5_exact hBridge19
def q11EdgeS000G039082F02LogPositive : QI := ⟨((218550225077 : Rat) / 68719476736), ((874200900319 : Rat) / 274877906944)⟩
theorem q11EdgeS000G039082F02LogPositive_exact : logPos q11EdgeS000G039082F02LogArgument q11EdgeS000G039082F02LogK = q11EdgeS000G039082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G039082F02LogArgument q11EdgeS000G039082F02LogK q11EdgeS000G039082F02LogDown q11EdgeS000G039082F02LogUp q11EdgeS000G039082F02LogY q11EdgeS000G039082F02LogH0 q11EdgeS000G039082F02LogP6 q11EdgeS000G039082F02LogPositive
    q11EdgeS000G039082F02LogDown_exact q11EdgeS000G039082F02LogUp_exact q11EdgeS000G039082F02LogY_exact q11EdgeS000G039082F02LogH0_exact q11EdgeS000G039082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F02LogDown = N3.frac (413254096927) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G039082F02LogUp = N3.frac (826508193855) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G039082F02LogY = N3.frac (-136501716961) (963009910815) := rfl
  have hBridge7 : q11EdgeS000G039082F02LogH0 = N3.frac (17726019998645332086611796985498945712197173868322822279441217688981071232609250750694681895935096693483666545619597173044) (17606662417449851524480106196396559503695403605733111804371697226061760922023012710704846495020357136125408411902255859375) := rfl
  have hBridge8 : q11EdgeS000G039082F02LogP6 = N3.frac (41846329388030140396573211221919405791645590226241465409234321027835549887532036249342323518794316558552813117283777860075443717269121) (636163987057938358932059110776216083020293069465737843957325146034793137318878691124263647151754083055408343262854648477997841173049824462890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (413254096927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413254096926 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G039082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (963009910815 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 963009910814 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-136501716961 : Int) * 1 < (0 : Int) * 963009910815 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136501716960 rfl
  have hBridge16 : q11EdgeS000G039082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G039082F02LogY) = N3.frac (136501716961) (963009910815) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-136501716961) (963009910815))
  have hInt18 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17606662417449851524480106196396559503695403605733111804371697226061760922023012710704846495020357136125408411902255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16955390404378193816324578857433579642026551289282473421420411872779919279199233639913485618957819467269578369401442199634029931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-136501716961 : Int) * (17726019998645332086611796985498945712197173868322822279441217688981071232609250750694681895935096693483666545619597173044 : Int) * (16955390404378193816324578857433579642026551289282473421420411872779919279199233639913485618957819467269578369401442199634029931640625 : Int) = (-2419632164700110723910535049598170108970243192797907370564989946218480713880207339481602242286863425280074423886670847689687826799284 : Int) * 963009910815 * 17606662417449851524480106196396559503695403605733111804371697226061760922023012710704846495020357136125408411902255859375 := rfl
  have hBridge22 : (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogH0) = N3.frac (-2419632164700110723910535049598170108970243192797907370564989946218480713880207339481602242286863425280074423886670847689687826799284) (16955390404378193816324578857433579642026551289282473421420411872779919279199233639913485618957819467269578369401442199634029931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16955390404378193816324578857433579642026551289282473421420411872779919279199233639913485618957819467269578369401442199634029931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16955390404378193816324578857433579642026551289282473421420411872779919279199233639913485618957819467269578369401442199634029931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2419632164700110723910535049598170108970243192797907370564989946218480713880207339481602242286863425280074423886670847689687826799284 : Int) * (16955390404378193816324578857433579642026551289282473421420411872779919279199233639913485618957819467269578369401442199634029931640625 : Int) = (-4839264329400221447821070099196340217940486385595814741129979892436961427760414678963204484573726850560148847773341695379375653598568 : Int) * 1 * 16955390404378193816324578857433579642026551289282473421420411872779919279199233639913485618957819467269578369401442199634029931640625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogH0)) = N3.frac (-4839264329400221447821070099196340217940486385595814741129979892436961427760414678963204484573726850560148847773341695379375653598568) (16955390404378193816324578857433579642026551289282473421420411872779919279199233639913485618957819467269578369401442199634029931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (636163987057938358932059110776216083020293069465737843957325146034793137318878691124263647151754083055408343262854648477997841173049824462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (612632224440380033272929702912912055532541064661362800807514075548922990056427416555381066926157328294000891348968561133104876517821246437559706058349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136501716961 : Int) * (41846329388030140396573211221919405791645590226241465409234321027835549887532036249342323518794316558552813117283777860075443717269121 : Int) * (612632224440380033272929702912912055532541064661362800807514075548922990056427416555381066926157328294000891348968561133104876517821246437559706058349609375 : Int) = (5712095809981666565750128772529311688524510495486200466133175324668618833201693394927717867360555362851011679905798342572816480401155262607261281 : Int) * 963009910815 * 636163987057938358932059110776216083020293069465737843957325146034793137318878691124263647151754083055408343262854648477997841173049824462890625 := rfl
  have hBridge32 : ((-q11EdgeS000G039082F02LogY) * q11EdgeS000G039082F02LogP6) = N3.frac (5712095809981666565750128772529311688524510495486200466133175324668618833201693394927717867360555362851011679905798342572816480401155262607261281) (612632224440380033272929702912912055532541064661362800807514075548922990056427416555381066926157328294000891348968561133104876517821246437559706058349609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (963009910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-136501716961 : Int) * (-136501716961 : Int) * (927388088327914253964225 : Int) = (18632718733300955075521 : Int) * 963009910815 * 963009910815 := rfl
  have hBridge37 : (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) = N3.frac (18632718733300955075521) (927388088327914253964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G039082F02LogY ^ 2) = (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogY) := pow_two q11EdgeS000G039082F02LogY
  have hBridge39 : (q11EdgeS000G039082F02LogY ^ 2) = N3.frac (18632718733300955075521) (927388088327914253964225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 927388088327914253964225 - (18632718733300955075521 : Int) * 1) * (927388088327914253964225 : Int) = (908755369594613298888704 : Int) * 1 * 927388088327914253964225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G039082F02LogY ^ 2)) = N3.frac (908755369594613298888704) (927388088327914253964225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (612632224440380033272929702912912055532541064661362800807514075548922990056427416555381066926157328294000891348968561133104876517821246437559706058349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (927388088327914253964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (600323457411103845171458011234953252888440168590793723656736365218651537976400397456710542150721473118326121820462972327280197777912668825950617600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (908755369594613298888704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5712095809981666565750128772529311688524510495486200466133175324668618833201693394927717867360555362851011679905798342572816480401155262607261281 : Int) * 927388088327914253964225 * (600323457411103845171458011234953252888440168590793723656736365218651537976400397456710542150721473118326121820462972327280197777912668825950617600000000000 : Int) = (5712095809981666565750128772529311688524510495486200466133175324668618833201693394927717867360555362851011679905798342572816480401155262607261281 : Int) * 612632224440380033272929702912912055532541064661362800807514075548922990056427416555381066926157328294000891348968561133104876517821246437559706058349609375 * (908755369594613298888704 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G039082F02LogY) * q11EdgeS000G039082F02LogP6) / ((1 : Rat) - (q11EdgeS000G039082F02LogY ^ 2))) = N3.frac (5712095809981666565750128772529311688524510495486200466133175324668618833201693394927717867360555362851011679905798342572816480401155262607261281) (600323457411103845171458011234953252888440168590793723656736365218651537976400397456710542150721473118326121820462972327280197777912668825950617600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (600323457411103845171458011234953252888440168590793723656736365218651537976400397456710542150721473118326121820462972327280197777912668825950617600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (300161728705551922585729005617476626444220084295396861828368182609325768988200198728355271075360736559163060910231486163640098888956334412975308800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5712095809981666565750128772529311688524510495486200466133175324668618833201693394927717867360555362851011679905798342572816480401155262607261281 : Int) * (300161728705551922585729005617476626444220084295396861828368182609325768988200198728355271075360736559163060910231486163640098888956334412975308800000000000 : Int) = (5712095809981666565750128772529311688524510495486200466133175324668618833201693394927717867360555362851011679905798342572816480401155262607261281 : Int) * 1 * 600323457411103845171458011234953252888440168590793723656736365218651537976400397456710542150721473118326121820462972327280197777912668825950617600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G039082F02LogY) * q11EdgeS000G039082F02LogP6) / ((1 : Rat) - (q11EdgeS000G039082F02LogY ^ 2)))) = N3.frac (5712095809981666565750128772529311688524510495486200466133175324668618833201693394927717867360555362851011679905798342572816480401155262607261281) (300161728705551922585729005617476626444220084295396861828368182609325768988200198728355271075360736559163060910231486163640098888956334412975308800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G039082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G039082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G039082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G039082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((826508193855 : Int) * 549755813888 - (413254096927 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G039082F02LogUp - q11EdgeS000G039082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826508193854 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (413254096927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (826508193854 : Int) = (1 : Int) * 1099511627776 * (413254096927 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G039082F02LogUp - q11EdgeS000G039082F02LogDown) / q11EdgeS000G039082F02LogDown) = N3.frac (1) (826508193854) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (16955390404378193816324578857433579642026551289282473421420411872779919279199233639913485618957819467269578369401442199634029931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (300161728705551922585729005617476626444220084295396861828368182609325768988200198728355271075360736559163060910231486163640098888956334412975308800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (660355803152214229688603812358448578177284185449873096022410001740516691774040437202381596365793620430158734002509269560008217555703935708545679360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4839264329400221447821070099196340217940486385595814741129979892436961427760414678963204484573726850560148847773341695379375653598568 : Int) * 300161728705551922585729005617476626444220084295396861828368182609325768988200198728355271075360736559163060910231486163640098888956334412975308800000000000 - (5712095809981666565750128772529311688524510495486200466133175324668618833201693394927717867360555362851011679905798342572816480401155262607261281 : Int) * 16955390404378193816324578857433579642026551289282473421420411872779919279199233639913485618957819467269578369401442199634029931640625) * (660355803152214229688603812358448578177284185449873096022410001740516691774040437202381596365793620430158734002509269560008217555703935708545679360000000000 : Int) = (-188473176193857755821764598198273964671310760572071778423170646675163888245984691168554999337565226073625455278608821188357754953270965570990030752575650927 : Int) * 16955390404378193816324578857433579642026551289282473421420411872779919279199233639913485618957819467269578369401442199634029931640625 * 300161728705551922585729005617476626444220084295396861828368182609325768988200198728355271075360736559163060910231486163640098888956334412975308800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082F02LogY) * q11EdgeS000G039082F02LogP6) / ((1 : Rat) - (q11EdgeS000G039082F02LogY ^ 2))))) = N3.frac (-188473176193857755821764598198273964671310760572071778423170646675163888245984691168554999337565226073625455278608821188357754953270965570990030752575650927) (660355803152214229688603812358448578177284185449873096022410001740516691774040437202381596365793620430158734002509269560008217555703935708545679360000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G039082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (660355803152214229688603812358448578177284185449873096022410001740516691774040437202381596365793620430158734002509269560008217555703935708545679360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6448787140158342086802771605062974396262540873533916953343847673247233318105863644554507777009703324513268886743254585546955249567421247153766400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-188473176193857755821764598198273964671310760572071778423170646675163888245984691168554999337565226073625455278608821188357754953270965570990030752575650927 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 660355803152214229688603812358448578177284185449873096022410001740516691774040437202381596365793620430158734002509269560008217555703935708545679360000000000) * (6448787140158342086802771605062974396262540873533916953343847673247233318105863644554507777009703324513268886743254585546955249567421247153766400000000000000000000 : Int) = (20509234759891796260818028897729910032915489194840103480646415052287772431032105250974374228266238870838893255713746769100001835112204280535792241827117196040706569 : Int) * 660355803152214229688603812358448578177284185449873096022410001740516691774040437202381596365793620430158734002509269560008217555703935708545679360000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082F02LogY) * q11EdgeS000G039082F02LogP6) / ((1 : Rat) - (q11EdgeS000G039082F02LogY ^ 2))))) + ((q11EdgeS000G039082F02LogK : Rat) * L2.lo)) = N3.frac (20509234759891796260818028897729910032915489194840103480646415052287772431032105250974374228266238870838893255713746769100001835112204280535792241827117196040706569) (6448787140158342086802771605062974396262540873533916953343847673247233318105863644554507777009703324513268886743254585546955249567421247153766400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (16955390404378193816324578857433579642026551289282473421420411872779919279199233639913485618957819467269578369401442199634029931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (300161728705551922585729005617476626444220084295396861828368182609325768988200198728355271075360736559163060910231486163640098888956334412975308800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3301779015761071148443019061792242890886420927249365480112050008702583458870202186011907981828968102150793670012546347800041087778519678542728396800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4839264329400221447821070099196340217940486385595814741129979892436961427760414678963204484573726850560148847773341695379375653598568 : Int) * 300161728705551922585729005617476626444220084295396861828368182609325768988200198728355271075360736559163060910231486163640098888956334412975308800000000000 + (5712095809981666565750128772529311688524510495486200466133175324668618833201693394927717867360555362851011679905798342572816480401155262607261281 : Int) * 16955390404378193816324578857433579642026551289282473421420411872779919279199233639913485618957819467269578369401442199634029931640625) * (3301779015761071148443019061792242890886420927249365480112050008702583458870202186011907981828968102150793670012546347800041087778519678542728396800000000000 : Int) = (-942365880843622671289226326544866990360908945712819661215156823120889584087213841512337741999416337286195058410321848983861211229752865286124737985518506453 : Int) * 16955390404378193816324578857433579642026551289282473421420411872779919279199233639913485618957819467269578369401442199634029931640625 * 300161728705551922585729005617476626444220084295396861828368182609325768988200198728355271075360736559163060910231486163640098888956334412975308800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082F02LogY) * q11EdgeS000G039082F02LogP6) / ((1 : Rat) - (q11EdgeS000G039082F02LogY ^ 2))))) = N3.frac (-942365880843622671289226326544866990360908945712819661215156823120889584087213841512337741999416337286195058410321848983861211229752865286124737985518506453) (3301779015761071148443019061792242890886420927249365480112050008702583458870202186011907981828968102150793670012546347800041087778519678542728396800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3301779015761071148443019061792242890886420927249365480112050008702583458870202186011907981828968102150793670012546347800041087778519678542728396800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826508193854 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3301779015761071148443019061792242890886420927249365480112050008702583458870202186011907981828968102150793670012546347800041087778519678542728396800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-942365880843622671289226326544866990360908945712819661215156823120889584087213841512337741999416337286195058410321848983861211229752865286124737985518506453 : Int) * 826508193854 + (1 : Int) * 3301779015761071148443019061792242890886420927249365480112050008702583458870202186011907981828968102150793670012546347800041087778519678542728396800000000000) * (3301779015761071148443019061792242890886420927249365480112050008702583458870202186011907981828968102150793670012546347800041087778519678542728396800000000000 : Int) = (-942365880839627817952848732524844307090674416557818129332123139446320995569155426011006691857152119996899141488791609998044258470383953100063118785518506453 : Int) * 3301779015761071148443019061792242890886420927249365480112050008702583458870202186011907981828968102150793670012546347800041087778519678542728396800000000000 * 826508193854 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082F02LogY) * q11EdgeS000G039082F02LogP6) / ((1 : Rat) - (q11EdgeS000G039082F02LogY ^ 2))))) + ((q11EdgeS000G039082F02LogUp - q11EdgeS000G039082F02LogDown) / q11EdgeS000G039082F02LogDown)) = N3.frac (-942365880839627817952848732524844307090674416557818129332123139446320995569155426011006691857152119996899141488791609998044258470383953100063118785518506453) (3301779015761071148443019061792242890886420927249365480112050008702583458870202186011907981828968102150793670012546347800041087778519678542728396800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G039082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3301779015761071148443019061792242890886420927249365480112050008702583458870202186011907981828968102150793670012546347800041087778519678542728396800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6448787140158342086802771605062974396262540873533916953343847673247233318105863644554507777009703324513268886743254585546955249567421247153766400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-942365880839627817952848732524844307090674416557818129332123139446320995569155426011006691857152119996899141488791609998044258470383953100063118785518506453 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 3301779015761071148443019061792242890886420927249365480112050008702583458870202186011907981828968102150793670012546347800041087778519678542728396800000000000) * (6448787140158342086802771605062974396262540873533916953343847673247233318105863644554507777009703324513268886743254585546955249567421247153766400000000000000000000 : Int) = (20509234760145040325608035056998134392306298729237568279939700596361493667480012047605782865229178365567970745583663441862694187936488668219165758265110060444444151 : Int) * 3301779015761071148443019061792242890886420927249365480112050008702583458870202186011907981828968102150793670012546347800041087778519678542728396800000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082F02LogY) * q11EdgeS000G039082F02LogP6) / ((1 : Rat) - (q11EdgeS000G039082F02LogY ^ 2))))) + ((q11EdgeS000G039082F02LogUp - q11EdgeS000G039082F02LogDown) / q11EdgeS000G039082F02LogDown)) + ((q11EdgeS000G039082F02LogK : Rat) * L2.hi)) = N3.frac (20509234760145040325608035056998134392306298729237568279939700596361493667480012047605782865229178365567970745583663441862694187936488668219165758265110060444444151) (6448787140158342086802771605062974396262540873533916953343847673247233318105863644554507777009703324513268886743254585546955249567421247153766400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6448787140158342086802771605062974396262540873533916953343847673247233318105863644554507777009703324513268886743254585546955249567421247153766400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3496803601232 : Int) * 6448787140158342086802771605062974396262540873533916953343847673247233318105863644554507777009703324513268886743254585546955249567421247153766400000000000000000000 ≤ (20509234759891796260818028897729910032915489194840103480646415052287772431032105250974374228266238870838893255713746769100001835112204280535792241827117196040706569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4448488522059513167818698496679335745985917302238858657667328192046118921244016817314689815394355507977743868213101128700952864500803668605655796238182038366060544 rfl
  have hInt115 : (20509234759891796260818028897729910032915489194840103480646415052287772431032105250974374228266238870838893255713746769100001835112204280535792241827117196040706569 : Int) * 1099511627776 < ((3496803601232 : Int)+1) * 6448787140158342086802771605062974396262540873533916953343847673247233318105863644554507777009703324513268886743254585546955249567421247153766400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2000298618098828918984073108383638650276623571295058295676519481201114396861846827239817961615347816535525018530153456846002385066617578548110603761817961633939455 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082F02LogY) * q11EdgeS000G039082F02LogP6) / ((1 : Rat) - (q11EdgeS000G039082F02LogY ^ 2))))) + ((q11EdgeS000G039082F02LogK : Rat) * L2.lo))) = N3.frac (3496803601232) 1099511627776 := root129_rdn_cert (3496803601232 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6448787140158342086802771605062974396262540873533916953343847673247233318105863644554507777009703324513268886743254585546955249567421247153766400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3496803601276 : Int)-1) * 6448787140158342086802771605062974396262540873533916953343847673247233318105863644554507777009703324513268886743254585546955249567421247153766400000000000000000000 < (20509234760145040325608035056998134392306298729237568279939700596361493667480012047605782865229178365567970745583663441862694187936488668219165758265110060444444151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5595435397121283229370793865935259606433844578901952655548905074912468434825784016417900239344075559619413101042945768318115137191150790740328307064538481532338175 rfl
  have hInt119 : (20509234760145040325608035056998134392306298729237568279939700596361493667480012047605782865229178365567970745583663441862694187936488668219165758265110060444444151 : Int) * 1099511627776 ≤ (3496803601276 : Int) * 6448787140158342086802771605062974396262540873533916953343847673247233318105863644554507777009703324513268886743254585546955249567421247153766400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 853351743037058857431977739127714789828696294631964297794942598334764883280079628136607537665627764893855785700308817228840112376270456413438092935461518467661824 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082F02LogY) * q11EdgeS000G039082F02LogP6) / ((1 : Rat) - (q11EdgeS000G039082F02LogY ^ 2))))) + ((q11EdgeS000G039082F02LogUp - q11EdgeS000G039082F02LogDown) / q11EdgeS000G039082F02LogDown)) + ((q11EdgeS000G039082F02LogK : Rat) * L2.hi))) = N3.frac (3496803601276) 1099511627776 := root129_rup_cert (3496803601276 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G039082F02LogPositive.lo = N3.frac (218550225077) (68719476736) := rfl
  have hBridge122 : q11EdgeS000G039082F02LogPositive.hi = N3.frac (874200900319) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3496803601232 : Int) * 68719476736 = (218550225077 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082F02LogY) * q11EdgeS000G039082F02LogP6) / ((1 : Rat) - (q11EdgeS000G039082F02LogY ^ 2))))) + ((q11EdgeS000G039082F02LogK : Rat) * L2.lo))) = q11EdgeS000G039082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3496803601276 : Int) * 274877906944 = (874200900319 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G039082F02LogY * q11EdgeS000G039082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082F02LogY) * q11EdgeS000G039082F02LogP6) / ((1 : Rat) - (q11EdgeS000G039082F02LogY ^ 2))))) + ((q11EdgeS000G039082F02LogUp - q11EdgeS000G039082F02LogDown) / q11EdgeS000G039082F02LogDown)) + ((q11EdgeS000G039082F02LogK : Rat) * L2.hi))) = q11EdgeS000G039082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G039082F02LogValue : QI := ⟨((218550225077 : Rat) / 68719476736), ((874200900319 : Rat) / 274877906944)⟩
theorem q11EdgeS000G039082F02LogValue_exact : logI q11EdgeS000G039082F02LogArgument = q11EdgeS000G039082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G039082F02LogArgument q11EdgeS000G039082F02LogK q11EdgeS000G039082F02LogPositive q11EdgeS000G039082F02LogValue q11EdgeS000G039082F02LogK_exact q11EdgeS000G039082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F02LogArgument = N3.frac (602468971265560028224884099085122256410472601) (25045941929481746637651382504050840025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25045941929481746637651382504050840025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25045941929481746637651382504050840024999999 rfl
  have hInt7 : (0 : Int) * 25045941929481746637651382504050840025000000 < (602468971265560028224884099085122256410472601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602468971265560028224884099085122256410472600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G039082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082F02LogPositive.lo = N3.frac (218550225077) (68719476736) := rfl
  have hBridge10 : q11EdgeS000G039082F02LogPositive.hi = N3.frac (874200900319) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G039082F02LogValue.lo = N3.frac (218550225077) (68719476736) := rfl
  have hBridge12 : q11EdgeS000G039082F02LogValue.hi = N3.frac (874200900319) (274877906944) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (218550225077 : Int) * 68719476736 = (218550225077 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS000G039082F02LogPositive.lo = q11EdgeS000G039082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (874200900319 : Int) * 274877906944 = (874200900319 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G039082F02LogPositive.hi = q11EdgeS000G039082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G039082F02AtanMagnitude : Rat := ((24542790479510547391301 : Rat) / 346996749850000000000)
def q11EdgeS000G039082F02AtanReduced : Rat := ((346996749850000000000 : Rat) / 24542790479510547391301)
def q11EdgeS000G039082F02AtanRatio : Rat := ((346996749850000000000 : Rat) / 24542790479510547391301)
def q11EdgeS000G039082F02AtanDown : Rat := ((15545378247 : Rat) / 1099511627776)
def q11EdgeS000G039082F02AtanUp : Rat := ((1943172281 : Rat) / 137438953472)
def q11EdgeS000G039082F02AtanIndex : Nat := 0
theorem q11EdgeS000G039082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G039082F02AtanArgument = q11EdgeS000G039082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G039082F02AtanArgument = N3.frac (24542790479510547391301) (346996749850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (0 : Int) * 346996749850000000000 ≤ (24542790479510547391301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24542790479510547391301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G039082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G039082F02AtanMagnitude = N3.frac (24542790479510547391301) (346996749850000000000) := rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24542790479510547391301 : Int) * 346996749850000000000 = (24542790479510547391301 : Int) * 346996749850000000000 := rfl
  have hBridge11 : q11EdgeS000G039082F02AtanArgument = q11EdgeS000G039082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G039082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G039082F02AtanMagnitude = q11EdgeS000G039082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G039082F02AtanMagnitude = N3.frac (24542790479510547391301) (346996749850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (1 : Int) * 346996749850000000000 < (24542790479510547391301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24195793729660547391300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G039082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24542790479510547391301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24542790479510547391301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 346996749850000000000 * (24542790479510547391301 : Int) = (346996749850000000000 : Int) * 1 * (24542790479510547391301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G039082F02AtanMagnitude) = N3.frac (346996749850000000000) (24542790479510547391301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G039082F02AtanReduced = N3.frac (346996749850000000000) (24542790479510547391301) := rfl
  have hInt14 : (24542790479510547391301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24542790479510547391301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (346996749850000000000 : Int) * 24542790479510547391301 = (346996749850000000000 : Int) * 24542790479510547391301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G039082F02AtanMagnitude) = q11EdgeS000G039082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G039082F02AtanIndex_exact : atIdx q11EdgeS000G039082F02AtanReduced = q11EdgeS000G039082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G039082F02AtanReduced = N3.frac (346996749850000000000) (24542790479510547391301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24542790479510547391301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24542790479510547391300 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (346996749850000000000 : Int) * 8 < (1 : Int) * 24542790479510547391301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21766816480710547391300 rfl
  have hBridge13 : q11EdgeS000G039082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G039082F02AtanIndex]
theorem q11EdgeS000G039082F02AtanRatio_exact : (q11EdgeS000G039082F02AtanReduced - (q11EdgeS000G039082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G039082F02AtanReduced * ((q11EdgeS000G039082F02AtanIndex : Rat) / 4)) = q11EdgeS000G039082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G039082F02AtanReduced = N3.frac (346996749850000000000) (24542790479510547391301) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G039082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G039082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G039082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G039082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24542790479510547391301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24542790479510547391301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((346996749850000000000 : Int) * 1 - (0 : Int) * 24542790479510547391301) * (24542790479510547391301 : Int) = (346996749850000000000 : Int) * 24542790479510547391301 * 1 := rfl
  have hBridge16 : (q11EdgeS000G039082F02AtanReduced - ((q11EdgeS000G039082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (346996749850000000000) (24542790479510547391301) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24542790479510547391301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (346996749850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24542790479510547391301 * 1 := rfl
  have hBridge22 : (q11EdgeS000G039082F02AtanReduced * ((q11EdgeS000G039082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G039082F02AtanReduced * ((q11EdgeS000G039082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24542790479510547391301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24542790479510547391301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (346996749850000000000 : Int) * 1 * (24542790479510547391301 : Int) = (346996749850000000000 : Int) * 24542790479510547391301 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082F02AtanReduced - ((q11EdgeS000G039082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082F02AtanReduced * ((q11EdgeS000G039082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (346996749850000000000) (24542790479510547391301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G039082F02AtanRatio = N3.frac (346996749850000000000) (24542790479510547391301) := rfl
  have hInt35 : (24542790479510547391301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24542790479510547391301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (346996749850000000000 : Int) * 24542790479510547391301 = (346996749850000000000 : Int) * 24542790479510547391301 := rfl
  have hBridge38 : ((q11EdgeS000G039082F02AtanReduced - ((q11EdgeS000G039082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082F02AtanReduced * ((q11EdgeS000G039082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G039082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G039082F02AtanDown_exact : rdn q11EdgeS000G039082F02AtanRatio = q11EdgeS000G039082F02AtanDown := by
  have hBridge1 : q11EdgeS000G039082F02AtanRatio = N3.frac (346996749850000000000) (24542790479510547391301) := rfl
  have hInt2 : 0 < (24542790479510547391301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15545378247 : Int) * 24542790479510547391301 ≤ (346996749850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19693021209806837570653 rfl
  have hInt4 : (346996749850000000000 : Int) * 1099511627776 < ((15545378247 : Int)+1) * 24542790479510547391301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4849769269703709820647 rfl
  have hBridge5 : (rdn q11EdgeS000G039082F02AtanRatio) = N3.frac (15545378247) 1099511627776 := root129_rdn_cert (15545378247 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082F02AtanDown = N3.frac (15545378247) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15545378247 : Int) * 1099511627776 = (15545378247 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G039082F02AtanRatio) = q11EdgeS000G039082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G039082F02AtanUp_exact : rup q11EdgeS000G039082F02AtanRatio = q11EdgeS000G039082F02AtanUp := by
  have hBridge1 : q11EdgeS000G039082F02AtanRatio = N3.frac (346996749850000000000) (24542790479510547391301) := rfl
  have hInt2 : 0 < (24542790479510547391301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15545378248 : Int)-1) * 24542790479510547391301 < (346996749850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19693021209806837570652 rfl
  have hInt4 : (346996749850000000000 : Int) * 1099511627776 ≤ (15545378248 : Int) * 24542790479510547391301 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4849769269703709820648 rfl
  have hBridge5 : (rup q11EdgeS000G039082F02AtanRatio) = N3.frac (15545378248) 1099511627776 := root129_rup_cert (15545378248 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082F02AtanUp = N3.frac (1943172281) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15545378248 : Int) * 137438953472 = (1943172281 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G039082F02AtanRatio) = q11EdgeS000G039082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G039082F02AtanH0 : Rat := ((142014281129042216813949080854308959485080505094273922483956788783327674245616252512099215558931685930761486681205342522571 : Rat) / (55 * 2 ^ 400))
def q11EdgeS000G039082F02AtanH1 : Rat := ((117465198841378847807028384530901555251515150990950633352402321813949109794980277048630343443706703 : Rat) / (165 * 2 ^ 320))
def q11EdgeS000G039082F02AtanH2 : Rat := ((19432543121216987301485578900925989676302627066883203253020709463045639851 : Rat) / (55 * 2 ^ 240))
def q11EdgeS000G039082F02AtanH3 : Rat := ((16074018934885042735610624913605097139769158211751 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G039082F02AtanH4 : Rat := ((13296009086697340214630855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G039082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082F02AtanP1 : Rat := ((241658784842300793009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G039082F02AtanP2 : Rat := ((58398968291457427511051908015590263274081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G039082F02AtanP3 : Rat := ((14112623713357656822890987684849551298348475468481515015699729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G039082F02AtanP4 : Rat := ((3410439497506650050107912096442876180612543823423819684299900302051158821726394561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G039082F02AtanP5 : Rat := ((824162664745643976281683921462220128128490010514053755385825987900545798046602995143022021156724424049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G039082F02AtanP6 : Rat := ((199166148074824858688823106433357972313367980453322168338894384972380344859362219855597073665518321531840654265351490673441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G039082F02AtanH6_exact : hsum (-q11EdgeS000G039082F02AtanDown ^ 2) 6 0 = q11EdgeS000G039082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G039082F02AtanDown = N3.frac (15545378247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15545378247 : Int) * (15545378247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (241658784842300793009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F02AtanDown ^ 2) = (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) := pow_two q11EdgeS000G039082F02AtanDown
  have hBridge8 : (q11EdgeS000G039082F02AtanDown ^ 2) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F02AtanDown ^ 2)) = N3.frac (-241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G039082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G039082F02AtanH5_exact : hsum (-q11EdgeS000G039082F02AtanDown ^ 2) 5 1 = q11EdgeS000G039082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G039082F02AtanDown = N3.frac (15545378247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15545378247 : Int) * (15545378247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (241658784842300793009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F02AtanDown ^ 2) = (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) := pow_two q11EdgeS000G039082F02AtanDown
  have hBridge8 : (q11EdgeS000G039082F02AtanDown ^ 2) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F02AtanDown ^ 2)) = N3.frac (-241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-241658784842300793009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F02AtanDown ^ 2)) * q11EdgeS000G039082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082F02AtanDown ^ 2)) * q11EdgeS000G039082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082F02AtanDown ^ 2)) * q11EdgeS000G039082F02AtanH6)) = q11EdgeS000G039082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F02AtanDown ^ 2) 5 0 q11EdgeS000G039082F02AtanH6 q11EdgeS000G039082F02AtanH5 q11EdgeS000G039082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9a51737c590cf3a5 : q11EdgeS000G039082F02AtanH4 = N3.frac (13296009086697340214630855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G039082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F02AtanH4_exact : hsum (-q11EdgeS000G039082F02AtanDown ^ 2) 4 2 = q11EdgeS000G039082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G039082F02AtanDown = N3.frac (15545378247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15545378247 : Int) * (15545378247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (241658784842300793009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F02AtanDown ^ 2) = (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) := pow_two q11EdgeS000G039082F02AtanDown
  have hBridge8 : (q11EdgeS000G039082F02AtanDown ^ 2) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F02AtanDown ^ 2)) = N3.frac (-241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F02AtanH4 = N3.frac (13296009086697340214630855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9a51737c590cf3a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-241658784842300793009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-241658784842300793009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F02AtanDown ^ 2)) * q11EdgeS000G039082F02AtanH5) = N3.frac (-241658784842300793009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-241658784842300793009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296009086697340214630855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082F02AtanDown ^ 2)) * q11EdgeS000G039082F02AtanH5)) = N3.frac (13296009086697340214630855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296009086697340214630855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296009086697340214630855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082F02AtanDown ^ 2)) * q11EdgeS000G039082F02AtanH5)) = q11EdgeS000G039082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F02AtanDown ^ 2) 4 1 q11EdgeS000G039082F02AtanH5 q11EdgeS000G039082F02AtanH4 q11EdgeS000G039082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e5f4e02cae530a38 : q11EdgeS000G039082F02AtanH3 = N3.frac (16074018934885042735610624913605097139769158211751) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G039082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F02AtanH3_exact : hsum (-q11EdgeS000G039082F02AtanDown ^ 2) 3 3 = q11EdgeS000G039082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G039082F02AtanDown = N3.frac (15545378247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15545378247 : Int) * (15545378247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (241658784842300793009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F02AtanDown ^ 2) = (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) := pow_two q11EdgeS000G039082F02AtanDown
  have hBridge8 : (q11EdgeS000G039082F02AtanDown ^ 2) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F02AtanDown ^ 2)) = N3.frac (-241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F02AtanH3 = N3.frac (16074018934885042735610624913605097139769158211751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e5f4e02cae530a38
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F02AtanH4 = N3.frac (13296009086697340214630855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9a51737c590cf3a5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-241658784842300793009 : Int) * (13296009086697340214630855 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-357010822127052089986892324859439492299965855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F02AtanDown ^ 2)) * q11EdgeS000G039082F02AtanH4) = N3.frac (-357010822127052089986892324859439492299965855) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-357010822127052089986892324859439492299965855 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16074018934885042735610624913605097139769158211751 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082F02AtanDown ^ 2)) * q11EdgeS000G039082F02AtanH4)) = N3.frac (16074018934885042735610624913605097139769158211751) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16074018934885042735610624913605097139769158211751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16074018934885042735610624913605097139769158211751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082F02AtanDown ^ 2)) * q11EdgeS000G039082F02AtanH4)) = q11EdgeS000G039082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F02AtanDown ^ 2) 3 2 q11EdgeS000G039082F02AtanH4 q11EdgeS000G039082F02AtanH3 q11EdgeS000G039082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_97d43b7a60914319 : q11EdgeS000G039082F02AtanH2 = N3.frac (19432543121216987301485578900925989676302627066883203253020709463045639851) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G039082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F02AtanH2_exact : hsum (-q11EdgeS000G039082F02AtanDown ^ 2) 2 4 = q11EdgeS000G039082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G039082F02AtanDown = N3.frac (15545378247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15545378247 : Int) * (15545378247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (241658784842300793009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F02AtanDown ^ 2) = (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) := pow_two q11EdgeS000G039082F02AtanDown
  have hBridge8 : (q11EdgeS000G039082F02AtanDown ^ 2) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F02AtanDown ^ 2)) = N3.frac (-241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F02AtanH2 = N3.frac (19432543121216987301485578900925989676302627066883203253020709463045639851) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97d43b7a60914319
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F02AtanH3 = N3.frac (16074018934885042735610624913605097139769158211751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e5f4e02cae530a38
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-241658784842300793009 : Int) * (16074018934885042735610624913605097139769158211751 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-554918269048064786138721449222799559939159749721057263391750234635537 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F02AtanDown ^ 2)) * q11EdgeS000G039082F02AtanH3) = N3.frac (-554918269048064786138721449222799559939159749721057263391750234635537) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-554918269048064786138721449222799559939159749721057263391750234635537 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19432543121216987301485578900925989676302627066883203253020709463045639851 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082F02AtanDown ^ 2)) * q11EdgeS000G039082F02AtanH3)) = N3.frac (19432543121216987301485578900925989676302627066883203253020709463045639851) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19432543121216987301485578900925989676302627066883203253020709463045639851 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19432543121216987301485578900925989676302627066883203253020709463045639851 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082F02AtanDown ^ 2)) * q11EdgeS000G039082F02AtanH3)) = q11EdgeS000G039082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F02AtanDown ^ 2) 2 3 q11EdgeS000G039082F02AtanH3 q11EdgeS000G039082F02AtanH2 q11EdgeS000G039082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9afb981b497316e2 : q11EdgeS000G039082F02AtanH1 = N3.frac (117465198841378847807028384530901555251515150990950633352402321813949109794980277048630343443706703) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G039082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F02AtanH1_exact : hsum (-q11EdgeS000G039082F02AtanDown ^ 2) 1 5 = q11EdgeS000G039082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G039082F02AtanDown = N3.frac (15545378247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15545378247 : Int) * (15545378247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (241658784842300793009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F02AtanDown ^ 2) = (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) := pow_two q11EdgeS000G039082F02AtanDown
  have hBridge8 : (q11EdgeS000G039082F02AtanDown ^ 2) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F02AtanDown ^ 2)) = N3.frac (-241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F02AtanH1 = N3.frac (117465198841378847807028384530901555251515150990950633352402321813949109794980277048630343443706703) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9afb981b497316e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F02AtanH2 = N3.frac (19432543121216987301485578900925989676302627066883203253020709463045639851) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97d43b7a60914319
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-241658784842300793009 : Int) * (19432543121216987301485578900925989676302627066883203253020709463045639851 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-4696044757068908232603102807937017211199246221756331561655538757658374318317734210857112601659 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F02AtanDown ^ 2)) * q11EdgeS000G039082F02AtanH2) = N3.frac (-4696044757068908232603102807937017211199246221756331561655538757658374318317734210857112601659) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-4696044757068908232603102807937017211199246221756331561655538757658374318317734210857112601659 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117465198841378847807028384530901555251515150990950633352402321813949109794980277048630343443706703 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082F02AtanDown ^ 2)) * q11EdgeS000G039082F02AtanH2)) = N3.frac (117465198841378847807028384530901555251515150990950633352402321813949109794980277048630343443706703) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117465198841378847807028384530901555251515150990950633352402321813949109794980277048630343443706703 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117465198841378847807028384530901555251515150990950633352402321813949109794980277048630343443706703 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082F02AtanDown ^ 2)) * q11EdgeS000G039082F02AtanH2)) = q11EdgeS000G039082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F02AtanDown ^ 2) 1 4 q11EdgeS000G039082F02AtanH2 q11EdgeS000G039082F02AtanH1 q11EdgeS000G039082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0275f6a206ab37f2 : q11EdgeS000G039082F02AtanH0 = N3.frac (142014281129042216813949080854308959485080505094273922483956788783327674245616252512099215558931685930761486681205342522571) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G039082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F02AtanH0_exact : hsum (-q11EdgeS000G039082F02AtanDown ^ 2) 0 6 = q11EdgeS000G039082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G039082F02AtanDown = N3.frac (15545378247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15545378247 : Int) * (15545378247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (241658784842300793009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F02AtanDown ^ 2) = (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) := pow_two q11EdgeS000G039082F02AtanDown
  have hBridge8 : (q11EdgeS000G039082F02AtanDown ^ 2) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F02AtanDown ^ 2)) = N3.frac (-241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F02AtanH0 = N3.frac (142014281129042216813949080854308959485080505094273922483956788783327674245616252512099215558931685930761486681205342522571) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0275f6a206ab37f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F02AtanH1 = N3.frac (117465198841378847807028384530901555251515150990950633352402321813949109794980277048630343443706703) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9afb981b497316e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-241658784842300793009 : Int) * (117465198841378847807028384530901555251515150990950633352402321813949109794980277048630343443706703 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-9462165737755617126473605856693603053313511333370721729475826407944965310013192531278871475894798213187777295769613109 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F02AtanDown ^ 2)) * q11EdgeS000G039082F02AtanH1) = N3.frac (-9462165737755617126473605856693603053313511333370721729475826407944965310013192531278871475894798213187777295769613109) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-9462165737755617126473605856693603053313511333370721729475826407944965310013192531278871475894798213187777295769613109 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (142014281129042216813949080854308959485080505094273922483956788783327674245616252512099215558931685930761486681205342522571 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082F02AtanDown ^ 2)) * q11EdgeS000G039082F02AtanH1)) = N3.frac (142014281129042216813949080854308959485080505094273922483956788783327674245616252512099215558931685930761486681205342522571) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (142014281129042216813949080854308959485080505094273922483956788783327674245616252512099215558931685930761486681205342522571 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (142014281129042216813949080854308959485080505094273922483956788783327674245616252512099215558931685930761486681205342522571 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082F02AtanDown ^ 2)) * q11EdgeS000G039082F02AtanH1)) = q11EdgeS000G039082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F02AtanDown ^ 2) 0 5 q11EdgeS000G039082F02AtanH1 q11EdgeS000G039082F02AtanH0 q11EdgeS000G039082F02AtanH1_exact hBridge33
theorem q11EdgeS000G039082F02AtanP0_exact : (q11EdgeS000G039082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G039082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G039082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3abee43847604e23 : q11EdgeS000G039082F02AtanP1 = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G039082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F02AtanP1_exact : (q11EdgeS000G039082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G039082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G039082F02AtanP1 = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3abee43847604e23
  have hBridge2 : q11EdgeS000G039082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082F02AtanDown = N3.frac (15545378247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15545378247 : Int) * (15545378247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (241658784842300793009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F02AtanDown ^ 2) = (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) := pow_two q11EdgeS000G039082F02AtanDown
  have hBridge10 : (q11EdgeS000G039082F02AtanDown ^ 2) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (241658784842300793009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (241658784842300793009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F02AtanP0 * (q11EdgeS000G039082F02AtanDown ^ 2)) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (241658784842300793009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (241658784842300793009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F02AtanP0 * (q11EdgeS000G039082F02AtanDown ^ 2)) = q11EdgeS000G039082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F02AtanDown ^ 2) 0 q11EdgeS000G039082F02AtanP0 q11EdgeS000G039082F02AtanP1 q11EdgeS000G039082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7b63cb71eb95ba9d : q11EdgeS000G039082F02AtanP2 = N3.frac (58398968291457427511051908015590263274081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G039082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F02AtanP2_exact : (q11EdgeS000G039082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G039082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G039082F02AtanP2 = N3.frac (58398968291457427511051908015590263274081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7b63cb71eb95ba9d
  have hBridge2 : q11EdgeS000G039082F02AtanP1 = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3abee43847604e23
  have hBridge3 : q11EdgeS000G039082F02AtanDown = N3.frac (15545378247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15545378247 : Int) * (15545378247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (241658784842300793009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F02AtanDown ^ 2) = (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) := pow_two q11EdgeS000G039082F02AtanDown
  have hBridge10 : (q11EdgeS000G039082F02AtanDown ^ 2) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (241658784842300793009 : Int) * (241658784842300793009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (58398968291457427511051908015590263274081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F02AtanP1 * (q11EdgeS000G039082F02AtanDown ^ 2)) = N3.frac (58398968291457427511051908015590263274081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58398968291457427511051908015590263274081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (58398968291457427511051908015590263274081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F02AtanP1 * (q11EdgeS000G039082F02AtanDown ^ 2)) = q11EdgeS000G039082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F02AtanDown ^ 2) 1 q11EdgeS000G039082F02AtanP1 q11EdgeS000G039082F02AtanP2 q11EdgeS000G039082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_72e6e60318a59b00 : q11EdgeS000G039082F02AtanP3 = N3.frac (14112623713357656822890987684849551298348475468481515015699729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G039082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F02AtanP3_exact : (q11EdgeS000G039082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G039082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G039082F02AtanP3 = N3.frac (14112623713357656822890987684849551298348475468481515015699729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_72e6e60318a59b00
  have hBridge2 : q11EdgeS000G039082F02AtanP2 = N3.frac (58398968291457427511051908015590263274081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7b63cb71eb95ba9d
  have hBridge3 : q11EdgeS000G039082F02AtanDown = N3.frac (15545378247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15545378247 : Int) * (15545378247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (241658784842300793009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F02AtanDown ^ 2) = (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) := pow_two q11EdgeS000G039082F02AtanDown
  have hBridge10 : (q11EdgeS000G039082F02AtanDown ^ 2) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58398968291457427511051908015590263274081 : Int) * (241658784842300793009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (14112623713357656822890987684849551298348475468481515015699729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F02AtanP2 * (q11EdgeS000G039082F02AtanDown ^ 2)) = N3.frac (14112623713357656822890987684849551298348475468481515015699729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14112623713357656822890987684849551298348475468481515015699729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (14112623713357656822890987684849551298348475468481515015699729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F02AtanP2 * (q11EdgeS000G039082F02AtanDown ^ 2)) = q11EdgeS000G039082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F02AtanDown ^ 2) 2 q11EdgeS000G039082F02AtanP2 q11EdgeS000G039082F02AtanP3 q11EdgeS000G039082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4f9c11ba530a9f12 : q11EdgeS000G039082F02AtanP4 = N3.frac (3410439497506650050107912096442876180612543823423819684299900302051158821726394561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G039082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F02AtanP4_exact : (q11EdgeS000G039082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G039082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G039082F02AtanP4 = N3.frac (3410439497506650050107912096442876180612543823423819684299900302051158821726394561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4f9c11ba530a9f12
  have hBridge2 : q11EdgeS000G039082F02AtanP3 = N3.frac (14112623713357656822890987684849551298348475468481515015699729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_72e6e60318a59b00
  have hBridge3 : q11EdgeS000G039082F02AtanDown = N3.frac (15545378247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15545378247 : Int) * (15545378247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (241658784842300793009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F02AtanDown ^ 2) = (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) := pow_two q11EdgeS000G039082F02AtanDown
  have hBridge10 : (q11EdgeS000G039082F02AtanDown ^ 2) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14112623713357656822890987684849551298348475468481515015699729 : Int) * (241658784842300793009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3410439497506650050107912096442876180612543823423819684299900302051158821726394561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F02AtanP3 * (q11EdgeS000G039082F02AtanDown ^ 2)) = N3.frac (3410439497506650050107912096442876180612543823423819684299900302051158821726394561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3410439497506650050107912096442876180612543823423819684299900302051158821726394561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3410439497506650050107912096442876180612543823423819684299900302051158821726394561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F02AtanP3 * (q11EdgeS000G039082F02AtanDown ^ 2)) = q11EdgeS000G039082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F02AtanDown ^ 2) 3 q11EdgeS000G039082F02AtanP3 q11EdgeS000G039082F02AtanP4 q11EdgeS000G039082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3ff5439a97e2fa0f : q11EdgeS000G039082F02AtanP5 = N3.frac (824162664745643976281683921462220128128490010514053755385825987900545798046602995143022021156724424049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G039082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F02AtanP5_exact : (q11EdgeS000G039082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G039082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G039082F02AtanP5 = N3.frac (824162664745643976281683921462220128128490010514053755385825987900545798046602995143022021156724424049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3ff5439a97e2fa0f
  have hBridge2 : q11EdgeS000G039082F02AtanP4 = N3.frac (3410439497506650050107912096442876180612543823423819684299900302051158821726394561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4f9c11ba530a9f12
  have hBridge3 : q11EdgeS000G039082F02AtanDown = N3.frac (15545378247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15545378247 : Int) * (15545378247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (241658784842300793009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F02AtanDown ^ 2) = (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) := pow_two q11EdgeS000G039082F02AtanDown
  have hBridge10 : (q11EdgeS000G039082F02AtanDown ^ 2) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3410439497506650050107912096442876180612543823423819684299900302051158821726394561 : Int) * (241658784842300793009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (824162664745643976281683921462220128128490010514053755385825987900545798046602995143022021156724424049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F02AtanP4 * (q11EdgeS000G039082F02AtanDown ^ 2)) = N3.frac (824162664745643976281683921462220128128490010514053755385825987900545798046602995143022021156724424049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (824162664745643976281683921462220128128490010514053755385825987900545798046602995143022021156724424049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (824162664745643976281683921462220128128490010514053755385825987900545798046602995143022021156724424049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F02AtanP4 * (q11EdgeS000G039082F02AtanDown ^ 2)) = q11EdgeS000G039082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F02AtanDown ^ 2) 4 q11EdgeS000G039082F02AtanP4 q11EdgeS000G039082F02AtanP5 q11EdgeS000G039082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c6ebd8bab4a2ede3 : q11EdgeS000G039082F02AtanP6 = N3.frac (199166148074824858688823106433357972313367980453322168338894384972380344859362219855597073665518321531840654265351490673441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G039082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F02AtanP6_exact : (q11EdgeS000G039082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G039082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G039082F02AtanP6 = N3.frac (199166148074824858688823106433357972313367980453322168338894384972380344859362219855597073665518321531840654265351490673441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c6ebd8bab4a2ede3
  have hBridge2 : q11EdgeS000G039082F02AtanP5 = N3.frac (824162664745643976281683921462220128128490010514053755385825987900545798046602995143022021156724424049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3ff5439a97e2fa0f
  have hBridge3 : q11EdgeS000G039082F02AtanDown = N3.frac (15545378247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15545378247 : Int) * (15545378247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (241658784842300793009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F02AtanDown ^ 2) = (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanDown) := pow_two q11EdgeS000G039082F02AtanDown
  have hBridge10 : (q11EdgeS000G039082F02AtanDown ^ 2) = N3.frac (241658784842300793009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (824162664745643976281683921462220128128490010514053755385825987900545798046602995143022021156724424049 : Int) * (241658784842300793009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (199166148074824858688823106433357972313367980453322168338894384972380344859362219855597073665518321531840654265351490673441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F02AtanP5 * (q11EdgeS000G039082F02AtanDown ^ 2)) = N3.frac (199166148074824858688823106433357972313367980453322168338894384972380344859362219855597073665518321531840654265351490673441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (199166148074824858688823106433357972313367980453322168338894384972380344859362219855597073665518321531840654265351490673441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (199166148074824858688823106433357972313367980453322168338894384972380344859362219855597073665518321531840654265351490673441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F02AtanP5 * (q11EdgeS000G039082F02AtanDown ^ 2)) = q11EdgeS000G039082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F02AtanDown ^ 2) 5 q11EdgeS000G039082F02AtanP5 q11EdgeS000G039082F02AtanP6 q11EdgeS000G039082F02AtanP5_exact hBridge19
def q11EdgeS000G039082F02AtanSeries : QI := ⟨((34695753116805534520380350950882654851775848147690444872343657255976982608597189856473479289428254888478008564580572825568712647942864372860999814206776528671 : Rat) / (715 * 2 ^ 520)), ((34695753119037584733856625968762137199039487625063378354114687697317050828249134265028191517176240331818357375285166329878165696329825228182872570841998176481 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS000G039082F02AtanShifted : QI := ⟨((34695753116805534520380350950882654851775848147690444872343657255976982608597189856473479289428254888478008564580572825568712647942864372860999814206776528671 : Rat) / (715 * 2 ^ 520)), ((34695753119037584733856625968762137199039487625063378354114687697317050828249134265028191517176240331818357375285166329878165696329825228182872570841998176481 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS000G039082F02AtanPositive : QI := ⟨((72866399212828915444692093405131344834643434101478893155091351428803848947338552851044318740048928534438233112254152626298171954512296836296103182625978122161285591709968739 : Rat) / (13637542724609375 * 2 ^ 520)), ((72866399212871488424156569052778495774828862475878668161531326138130521055777894354985833149458857726723950583727597441387042388415022683331763512638961733241931650280265373 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS000G039082F02AtanValue : QI := ⟨((1711564483623 : Rat) / 1099511627776), ((1711564483625 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d2a1d30543401e8e : q11EdgeS000G039082F02AtanSeries.lo = N3.frac (34695753116805534520380350950882654851775848147690444872343657255976982608597189856473479289428254888478008564580572825568712647942864372860999814206776528671) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2e5248d7146f167 : q11EdgeS000G039082F02AtanSeries.hi = N3.frac (34695753119037584733856625968762137199039487625063378354114687697317050828249134265028191517176240331818357375285166329878165696329825228182872570841998176481) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F02AtanSeries_exact : atser q11EdgeS000G039082F02AtanRatio = q11EdgeS000G039082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G039082F02AtanRatio q11EdgeS000G039082F02AtanDown q11EdgeS000G039082F02AtanUp q11EdgeS000G039082F02AtanH0 q11EdgeS000G039082F02AtanP6 q11EdgeS000G039082F02AtanSeries
    q11EdgeS000G039082F02AtanDown_exact q11EdgeS000G039082F02AtanUp_exact q11EdgeS000G039082F02AtanH0_exact q11EdgeS000G039082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F02AtanDown = N3.frac (15545378247) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G039082F02AtanUp = N3.frac (1943172281) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G039082F02AtanH0 = N3.frac (142014281129042216813949080854308959485080505094273922483956788783327674245616252512099215558931685930761486681205342522571) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0275f6a206ab37f2
  have hBridge7 : q11EdgeS000G039082F02AtanP6 = N3.frac (199166148074824858688823106433357972313367980453322168338894384972380344859362219855597073665518321531840654265351490673441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c6ebd8bab4a2ede3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (15545378247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15545378247 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G039082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (15545378247 : Int) * (142014281129042216813949080854308959485080505094273922483956788783327674245616252512099215558931685930761486681205342522571 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (2207665716626755477204221687678218674996574804936298518841466070840315623490905026911246249855580577027095563199389755390559329913037 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanH0) = N3.frac (2207665716626755477204221687678218674996574804936298518841466070840315623490905026911246249855580577027095563199389755390559329913037) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15545378247 : Int) * (199166148074824858688823106433357972313367980453322168338894384972380344859362219855597073665518321531840654265351490673441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3096113105821163286596079660780088777964258870645395634578320896180085108787087726836830230156805069521027424686842828923933102037927 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanP6) = N3.frac (3096113105821163286596079660780088777964258870645395634578320896180085108787087726836830230156805069521027424686842828923933102037927) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3096113105821163286596079660780088777964258870645395634578320896180085108787087726836830230156805069521027424686842828923933102037927 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3096113105821163286596079660780088777964258870645395634578320896180085108787087726836830230156805069521027424686842828923933102037927 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanP6) / (13 : Rat)) = N3.frac (3096113105821163286596079660780088777964258870645395634578320896180085108787087726836830230156805069521027424686842828923933102037927) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((2207665716626755477204221687678218674996574804936298518841466070840315623490905026911246249855580577027095563199389755390559329913037 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3096113105821163286596079660780088777964258870645395634578320896180085108787087726836830230156805069521027424686842828923933102037927 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (34695753116805534520380350950882654851775848147690444872343657255976982608597189856473479289428254888478008564580572825568712647942864372860999814206776528671 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanH0) - ((q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanP6) / (13 : Rat))) = N3.frac (34695753116805534520380350950882654851775848147690444872343657255976982608597189856473479289428254888478008564580572825568712647942864372860999814206776528671) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((2207665716626755477204221687678218674996574804936298518841466070840315623490905026911246249855580577027095563199389755390559329913037 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3096113105821163286596079660780088777964258870645395634578320896180085108787087726836830230156805069521027424686842828923933102037927 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (34695753116805534520380691523324295179737373716453130682109233324452753602116993471772059098790221468127960615905890074126359960959579925572181446848000700641 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanH0) + ((q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanP6) / (13 : Rat))) = N3.frac (34695753116805534520380691523324295179737373716453130682109233324452753602116993471772059098790221468127960615905890074126359960959579925572181446848000700641) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1943172281 : Int) * 1099511627776 - (15545378247 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G039082F02AtanUp - q11EdgeS000G039082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((34695753116805534520380691523324295179737373716453130682109233324452753602116993471772059098790221468127960615905890074126359960959579925572181446848000700641 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (34695753119037584733856625968762137199039487625063378354114687697317050828249134265028191517176240331818357375285166329878165696329825228182872570841998176481 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanH0) + ((q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G039082F02AtanUp - q11EdgeS000G039082F02AtanDown)) = N3.frac (34695753119037584733856625968762137199039487625063378354114687697317050828249134265028191517176240331818357375285166329878165696329825228182872570841998176481) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G039082F02AtanSeries.lo = N3.frac (34695753116805534520380350950882654851775848147690444872343657255976982608597189856473479289428254888478008564580572825568712647942864372860999814206776528671) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2a1d30543401e8e
  have hBridge52 : q11EdgeS000G039082F02AtanSeries.hi = N3.frac (34695753119037584733856625968762137199039487625063378354114687697317050828249134265028191517176240331818357375285166329878165696329825228182872570841998176481) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2e5248d7146f167
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (34695753116805534520380350950882654851775848147690444872343657255976982608597189856473479289428254888478008564580572825568712647942864372860999814206776528671 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (34695753116805534520380350950882654851775848147690444872343657255976982608597189856473479289428254888478008564580572825568712647942864372860999814206776528671 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanH0) - ((q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanP6) / (13 : Rat))) = q11EdgeS000G039082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (34695753119037584733856625968762137199039487625063378354114687697317050828249134265028191517176240331818357375285166329878165696329825228182872570841998176481 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (34695753119037584733856625968762137199039487625063378354114687697317050828249134265028191517176240331818357375285166329878165696329825228182872570841998176481 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanH0) + ((q11EdgeS000G039082F02AtanDown * q11EdgeS000G039082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G039082F02AtanUp - q11EdgeS000G039082F02AtanDown)) = q11EdgeS000G039082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e64854d7a41524a7 : q11EdgeS000G039082F02AtanShifted.lo = N3.frac (34695753116805534520380350950882654851775848147690444872343657255976982608597189856473479289428254888478008564580572825568712647942864372860999814206776528671) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d89db66f377ff96 : q11EdgeS000G039082F02AtanShifted.hi = N3.frac (34695753119037584733856625968762137199039487625063378354114687697317050828249134265028191517176240331818357375285166329878165696329825228182872570841998176481) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F02AtanShifted_exact : atanS q11EdgeS000G039082F02AtanReduced = q11EdgeS000G039082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G039082F02AtanReduced q11EdgeS000G039082F02AtanRatio q11EdgeS000G039082F02AtanIndex q11EdgeS000G039082F02AtanSeries q11EdgeS000G039082F02AtanShifted
    q11EdgeS000G039082F02AtanIndex_exact q11EdgeS000G039082F02AtanRatio_exact q11EdgeS000G039082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F02AtanSeries.lo = N3.frac (34695753116805534520380350950882654851775848147690444872343657255976982608597189856473479289428254888478008564580572825568712647942864372860999814206776528671) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2a1d30543401e8e
  have hBridge5 : q11EdgeS000G039082F02AtanSeries.hi = N3.frac (34695753119037584733856625968762137199039487625063378354114687697317050828249134265028191517176240331818357375285166329878165696329825228182872570841998176481) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2e5248d7146f167
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (34695753116805534520380350950882654851775848147690444872343657255976982608597189856473479289428254888478008564580572825568712647942864372860999814206776528671 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (34695753116805534520380350950882654851775848147690444872343657255976982608597189856473479289428254888478008564580572825568712647942864372860999814206776528671 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G039082F02AtanSeries.lo) = N3.frac (34695753116805534520380350950882654851775848147690444872343657255976982608597189856473479289428254888478008564580572825568712647942864372860999814206776528671) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (34695753119037584733856625968762137199039487625063378354114687697317050828249134265028191517176240331818357375285166329878165696329825228182872570841998176481 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (34695753119037584733856625968762137199039487625063378354114687697317050828249134265028191517176240331818357375285166329878165696329825228182872570841998176481 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G039082F02AtanSeries.hi) = N3.frac (34695753119037584733856625968762137199039487625063378354114687697317050828249134265028191517176240331818357375285166329878165696329825228182872570841998176481) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G039082F02AtanShifted.lo = N3.frac (34695753116805534520380350950882654851775848147690444872343657255976982608597189856473479289428254888478008564580572825568712647942864372860999814206776528671) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e64854d7a41524a7
  have hBridge17 : q11EdgeS000G039082F02AtanShifted.hi = N3.frac (34695753119037584733856625968762137199039487625063378354114687697317050828249134265028191517176240331818357375285166329878165696329825228182872570841998176481) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d89db66f377ff96
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (34695753116805534520380350950882654851775848147690444872343657255976982608597189856473479289428254888478008564580572825568712647942864372860999814206776528671 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (34695753116805534520380350950882654851775848147690444872343657255976982608597189856473479289428254888478008564580572825568712647942864372860999814206776528671 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G039082F02AtanSeries.lo) = q11EdgeS000G039082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (34695753119037584733856625968762137199039487625063378354114687697317050828249134265028191517176240331818357375285166329878165696329825228182872570841998176481 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (34695753119037584733856625968762137199039487625063378354114687697317050828249134265028191517176240331818357375285166329878165696329825228182872570841998176481 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G039082F02AtanSeries.hi) = q11EdgeS000G039082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G039082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7fb0118628038af6 : q11EdgeS000G039082F02AtanPositive.lo = N3.frac (72866399212828915444692093405131344834643434101478893155091351428803848947338552851044318740048928534438233112254152626298171954512296836296103182625978122161285591709968739) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ddada5d51d2f6443 : q11EdgeS000G039082F02AtanPositive.hi = N3.frac (72866399212871488424156569052778495774828862475878668161531326138130521055777894354985833149458857726723950583727597441387042388415022683331763512638961733241931650280265373) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F02AtanPositive_exact : atanP q11EdgeS000G039082F02AtanMagnitude = q11EdgeS000G039082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G039082F02AtanMagnitude q11EdgeS000G039082F02AtanReduced q11EdgeS000G039082F02AtanShifted q11EdgeS000G039082F02AtanPositive
    q11EdgeS000G039082F02AtanReduced_exact q11EdgeS000G039082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F02AtanMagnitude = N3.frac (24542790479510547391301) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (1 : Int) * 346996749850000000000 < (24542790479510547391301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24195793729660547391300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G039082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G039082F02AtanShifted.lo = N3.frac (34695753116805534520380350950882654851775848147690444872343657255976982608597189856473479289428254888478008564580572825568712647942864372860999814206776528671) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e64854d7a41524a7
  have hBridge24 : q11EdgeS000G039082F02AtanShifted.hi = N3.frac (34695753119037584733856625968762137199039487625063378354114687697317050828249134265028191517176240331818357375285166329878165696329825228182872570841998176481) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d89db66f377ff96
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (34695753119037584733856625968762137199039487625063378354114687697317050828249134265028191517176240331818357375285166329878165696329825228182872570841998176481 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (72866399212828915444692093405131344834643434101478893155091351428803848947338552851044318740048928534438233112254152626298171954512296836296103182625978122161285591709968739 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082F02AtanShifted.hi) = N3.frac (72866399212828915444692093405131344834643434101478893155091351428803848947338552851044318740048928534438233112254152626298171954512296836296103182625978122161285591709968739) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (34695753116805534520380350950882654851775848147690444872343657255976982608597189856473479289428254888478008564580572825568712647942864372860999814206776528671 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (72866399212871488424156569052778495774828862475878668161531326138130521055777894354985833149458857726723950583727597441387042388415022683331763512638961733241931650280265373 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082F02AtanShifted.lo) = N3.frac (72866399212871488424156569052778495774828862475878668161531326138130521055777894354985833149458857726723950583727597441387042388415022683331763512638961733241931650280265373) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G039082F02AtanPositive.lo = N3.frac (72866399212828915444692093405131344834643434101478893155091351428803848947338552851044318740048928534438233112254152626298171954512296836296103182625978122161285591709968739) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fb0118628038af6
  have hBridge46 : q11EdgeS000G039082F02AtanPositive.hi = N3.frac (72866399212871488424156569052778495774828862475878668161531326138130521055777894354985833149458857726723950583727597441387042388415022683331763512638961733241931650280265373) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ddada5d51d2f6443
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (72866399212828915444692093405131344834643434101478893155091351428803848947338552851044318740048928534438233112254152626298171954512296836296103182625978122161285591709968739 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (72866399212828915444692093405131344834643434101478893155091351428803848947338552851044318740048928534438233112254152626298171954512296836296103182625978122161285591709968739 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082F02AtanShifted.hi) = q11EdgeS000G039082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (72866399212871488424156569052778495774828862475878668161531326138130521055777894354985833149458857726723950583727597441387042388415022683331763512638961733241931650280265373 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (72866399212871488424156569052778495774828862475878668161531326138130521055777894354985833149458857726723950583727597441387042388415022683331763512638961733241931650280265373 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082F02AtanShifted.lo) = q11EdgeS000G039082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G039082F02AtanValue_exact : atanI q11EdgeS000G039082F02AtanArgument = q11EdgeS000G039082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G039082F02AtanArgument q11EdgeS000G039082F02AtanMagnitude q11EdgeS000G039082F02AtanPositive q11EdgeS000G039082F02AtanValue
    q11EdgeS000G039082F02AtanMagnitude_exact q11EdgeS000G039082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F02AtanArgument = N3.frac (24542790479510547391301) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (0 : Int) * 346996749850000000000 ≤ (24542790479510547391301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24542790479510547391301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G039082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082F02AtanPositive.lo = N3.frac (72866399212828915444692093405131344834643434101478893155091351428803848947338552851044318740048928534438233112254152626298171954512296836296103182625978122161285591709968739) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fb0118628038af6
  have hBridge10 : q11EdgeS000G039082F02AtanPositive.hi = N3.frac (72866399212871488424156569052778495774828862475878668161531326138130521055777894354985833149458857726723950583727597441387042388415022683331763512638961733241931650280265373) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ddada5d51d2f6443
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1711564483623 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (72866399212828915444692093405131344834643434101478893155091351428803848947338552851044318740048928534438233112254152626298171954512296836296103182625978122161285591709968739 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21390678262103572399806191894085658580629993159346314130435181217214864060177414216191537009062094044056782999449180559646516741204962518884440664432653749843059503964094464 rfl
  have hInt13 : (72866399212828915444692093405131344834643434101478893155091351428803848947338552851044318740048928534438233112254152626298171954512296836296103182625978122161285591709968739 : Int) * 1099511627776 < ((1711564483623 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25418807430811256341382420770549009296067988099069512359175885346559849228409431918639225311198335403200896583574928455785290027401198601778157280095423050156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS000G039082F02AtanPositive.lo) = N3.frac (1711564483623) 1099511627776 := root129_rdn_cert (1711564483623 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1711564483625 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (72866399212871488424156569052778495774828862475878668161531326138130521055777894354985833149458857726723950583727597441387042388415022683331763512638961733241931650280265373 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21390678519448583769448333961500153916086196199907963128865813536598514727880996274231312555771783732609257212896328425760222490246075169826800153596235218188546876477800447 rfl
  have hInt17 : (72866399212871488424156569052778495774828862475878668161531326138130521055777894354985833149458857726723950583727597441387042388415022683331763512638961733241931650280265373 : Int) * 1099511627776 ≤ (1711564483625 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25418807173466244971740278703134513960611785058507863360745253027176198560705849860599449764488645714648422370127780589671584278360085950835797790931841581811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS000G039082F02AtanPositive.hi) = N3.frac (1711564483625) 1099511627776 := root129_rup_cert (1711564483625 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G039082F02AtanValue.lo = N3.frac (1711564483623) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G039082F02AtanValue.hi = N3.frac (1711564483625) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1711564483623 : Int) * 1099511627776 = (1711564483623 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G039082F02AtanPositive.lo) = q11EdgeS000G039082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1711564483625 : Int) * 1099511627776 = (1711564483625 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G039082F02AtanPositive.hi) = q11EdgeS000G039082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G039082F02 : EV := ⟨⟨((1650432501909 : Rat) / 549755813888), ((3300865003927 : Rat) / 1099511627776)⟩, ⟨((218550225077 : Rat) / 137438953472), ((874200900319 : Rat) / 549755813888)⟩, ⟨((1711564483623 : Rat) / 1099511627776), ((1711564483625 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G039082F02AtU_exact : edge q11EdgeS000G039082F02U q11EdgeS000G039082Y = q11EdgeS000G039082F02 := by
  refine q11Edge082_exact q11EdgeS000G039082F02U q11EdgeS000G039082Y q11EdgeS000G039082F02LogArgument q11EdgeS000G039082F02AtanArgument q11EdgeS000G039082F02LogValue q11EdgeS000G039082F02AtanValue q11EdgeS000G039082F02
    q11EdgeS000G039082F02LogArgument_exact q11EdgeS000G039082F02AtanArgument_exact q11EdgeS000G039082F02LogValue_exact q11EdgeS000G039082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F02U = N3.frac (24542790479510547391301) (5004592084224422245000) := rfl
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
  have hInt18 : (0 : Int) * 5004592084224422245000 ≤ (24542790479510547391301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24542790479510547391301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G039082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000918416844884449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000918416844884448 rfl
  have hInt22 : (0 : Int) * 1000918416844884449 ≤ (69399349970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69399349970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G039082F02LogValue.lo = N3.frac (218550225077) (68719476736) := rfl
  have hBridge25 : q11EdgeS000G039082F02LogValue.hi = N3.frac (874200900319) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (218550225077 : Int) * (137438953472 : Int) = (218550225077 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F02LogValue.lo) = N3.frac (218550225077) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (874200900319 : Int) * (549755813888 : Int) = (874200900319 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F02LogValue.hi) = N3.frac (874200900319) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G039082F02AtanValue.lo = N3.frac (1711564483623) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G039082F02AtanValue.hi = N3.frac (1711564483625) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((218550225077 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (81111271605 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F02LogValue.lo) - (1 : Rat)) = N3.frac (81111271605) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137565179722011974827327356928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24542790479510547391301 : Int) * (81111271605 : Int) * (137565179722011974827327356928000 : Int) = (398139388905637639383607925061621 : Int) * 5004592084224422245000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS000G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F02LogValue.lo) - (1 : Rat))) = N3.frac (398139388905637639383607925061621) (137565179722011974827327356928000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (69399349970000000 : Int) * (1711564483623 : Int) * (8597823732625748426707959808 : Int) = (927980176524803988603984375 : Int) * 1000918416844884449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G039082Y * q11EdgeS000G039082F02AtanValue.lo) = N3.frac (927980176524803988603984375) (8597823732625748426707959808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137565179722011974827327356928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (389703058702583498094411776000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((398139388905637639383607925061621 : Int) * 8597823732625748426707959808 + (927980176524803988603984375 : Int) * 137565179722011974827327356928000) * (389703058702583498094411776000 : Int) = (1169935047393865448162242705557 : Int) * 137565179722011974827327356928000 * 8597823732625748426707959808 := rfl
  have hBridge57 : ((q11EdgeS000G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F02AtanValue.lo)) = N3.frac (1169935047393865448162242705557) (389703058702583498094411776000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((874200900319 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (324445086431 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F02LogValue.hi) - (1 : Rat)) = N3.frac (324445086431) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24542790479510547391301 : Int) * (324445086431 : Int) * (2751303594440239496546547138560000 : Int) = (7962787778382723482946774522536731 : Int) * 5004592084224422245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F02LogValue.hi) - (1 : Rat))) = N3.frac (7962787778382723482946774522536731) (2751303594440239496546547138560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (69399349970000000 : Int) * (1711564483625 : Int) * (8597823732625748426707959808 : Int) = (927980176525888353447265625 : Int) * 1000918416844884449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G039082Y * q11EdgeS000G039082F02AtanValue.hi) = N3.frac (927980176525888353447265625) (8597823732625748426707959808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7962787778382723482946774522536731 : Int) * 8597823732625748426707959808 + (927980176525888353447265625 : Int) * 2751303594440239496546547138560000) * (2751303594440239496546547138560000 : Int) = (8259741434871007756049899522536731 : Int) * 2751303594440239496546547138560000 * 8597823732625748426707959808 := rfl
  have hBridge77 : ((q11EdgeS000G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F02AtanValue.hi)) = N3.frac (8259741434871007756049899522536731) (2751303594440239496546547138560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (389703058702583498094411776000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3300865003818 : Int) * 389703058702583498094411776000 ≤ (1169935047393865448162242705557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31148941716902219055189983232 rfl
  have hInt80 : (1169935047393865448162242705557 : Int) * 1099511627776 < ((3300865003818 : Int)+1) * 389703058702583498094411776000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358554116985681279039221792767 rfl
  have hBridge81 : (rdn ((q11EdgeS000G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F02AtanValue.lo))) = N3.frac (3300865003818) 1099511627776 := root129_rdn_cert (3300865003818 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2751303594440239496546547138560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3300865003927 : Int)-1) * 2751303594440239496546547138560000 < (8259741434871007756049899522536731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296568903447551941007832573280255 rfl
  have hInt84 : (8259741434871007756049899522536731 : Int) * 1099511627776 ≤ (3300865003927 : Int) * 2751303594440239496546547138560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2454734690992687555538714565279744 rfl
  have hBridge85 : (rup ((q11EdgeS000G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F02AtanValue.hi))) = N3.frac (3300865003927) 1099511627776 := root129_rup_cert (3300865003927 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G039082F02.g.lo = N3.frac (1650432501909) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3300865003818 : Int) * 549755813888 = (1650432501909 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F02AtanValue.lo))) = q11EdgeS000G039082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G039082F02.g.hi = N3.frac (3300865003927) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3300865003927 : Int) * 1099511627776 = (3300865003927 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F02AtanValue.hi))) = q11EdgeS000G039082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G039082F02.l.lo = N3.frac (218550225077) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (218550225077 : Int) * 137438953472 = (218550225077 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F02LogValue.lo) = q11EdgeS000G039082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G039082F02.l.hi = N3.frac (874200900319) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (874200900319 : Int) * 549755813888 = (874200900319 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F02LogValue.hi) = q11EdgeS000G039082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G039082F02.a.lo = N3.frac (1711564483623) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1711564483623 : Int) * 1099511627776 = (1711564483623 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G039082F02AtanValue.lo = q11EdgeS000G039082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G039082F02.a.hi = N3.frac (1711564483625) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1711564483625 : Int) * 1099511627776 = (1711564483625 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G039082F02AtanValue.hi = q11EdgeS000G039082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G039082F02_exact : edge (q11EdgeS000G039082X + frequencyEdge 2) q11EdgeS000G039082Y = q11EdgeS000G039082F02 := by
  rw [q11EdgeS000G039082F02U_exact]
  exact q11EdgeS000G039082F02AtU_exact

end Li2Lean.P0.Q11Data
end
