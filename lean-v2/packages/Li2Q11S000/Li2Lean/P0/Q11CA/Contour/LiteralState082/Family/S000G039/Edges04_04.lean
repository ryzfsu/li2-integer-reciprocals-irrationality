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
def q11EdgeS000G039082P04U : Rat := ((8277866205781175095051 : Rat) / 5004592084224422245000)
def q11EdgeS000G039082P04LogArgument : Rat := ((68643475665220491339653405832037938884692601 : Rat) / 25045941929481746637651382504050840025000000)
def q11EdgeS000G039082P04AtanArgument : Rat := ((8277866205781175095051 : Rat) / 346996749850000000000)
theorem q11EdgeS000G039082P04U_exact : q11EdgeS000G039082X - pinnedEdge 4 = q11EdgeS000G039082P04U := by
  have hBridge1 : q11EdgeS000G039082X = N3.frac (12031310268949491778801) (5004592084224422245000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031310268949491778801 : Int) * 32 - (24 : Int) * 5004592084224422245000) * (5004592084224422245000 : Int) = (8277866205781175095051 : Int) * 5004592084224422245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G039082X - pinnedEdge 4) = N3.frac (8277866205781175095051) (5004592084224422245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G039082P04U = N3.frac (8277866205781175095051) (5004592084224422245000) := rfl
  have hInt9 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8277866205781175095051 : Int) * 5004592084224422245000 = (8277866205781175095051 : Int) * 5004592084224422245000 := rfl
  have hBridge12 : (q11EdgeS000G039082X - pinnedEdge 4) = q11EdgeS000G039082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G039082P04LogArgument_exact : q11EdgeS000G039082P04U ^ 2 + q11EdgeS000G039082Y ^ 2 = q11EdgeS000G039082P04LogArgument := by
  have hBridge1 : q11EdgeS000G039082P04U = N3.frac (8277866205781175095051) (5004592084224422245000) := rfl
  have hInt2 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8277866205781175095051 : Int) * (8277866205781175095051 : Int) * (25045941929481746637651382504050840025000000 : Int) = (68523068920814027864630905832037938884692601 : Int) * 5004592084224422245000 * 5004592084224422245000 := rfl
  have hBridge6 : (q11EdgeS000G039082P04U * q11EdgeS000G039082P04U) = N3.frac (68523068920814027864630905832037938884692601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P04U ^ 2) = (q11EdgeS000G039082P04U * q11EdgeS000G039082P04U) := pow_two q11EdgeS000G039082P04U
  have hBridge8 : (q11EdgeS000G039082P04U ^ 2) = N3.frac (68523068920814027864630905832037938884692601) (25045941929481746637651382504050840025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68523068920814027864630905832037938884692601 : Int) * 1001837677179269865506055300162033601 + (4816269776258539000900000000000000 : Int) * 25045941929481746637651382504050840025000000) * (25045941929481746637651382504050840025000000 : Int) = (68643475665220491339653405832037938884692601 : Int) * 25045941929481746637651382504050840025000000 * 1001837677179269865506055300162033601 := rfl
  have hBridge21 : ((q11EdgeS000G039082P04U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = N3.frac (68643475665220491339653405832037938884692601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G039082P04LogArgument = N3.frac (68643475665220491339653405832037938884692601) (25045941929481746637651382504050840025000000) := rfl
  have hInt23 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68643475665220491339653405832037938884692601 : Int) * 25045941929481746637651382504050840025000000 = (68643475665220491339653405832037938884692601 : Int) * 25045941929481746637651382504050840025000000 := rfl
  have hBridge26 : ((q11EdgeS000G039082P04U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = q11EdgeS000G039082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G039082P04AtanArgument_exact : q11EdgeS000G039082P04U / q11EdgeS000G039082Y = q11EdgeS000G039082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G039082P04U = N3.frac (8277866205781175095051) (5004592084224422245000) := rfl
  have hBridge2 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69399349970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8277866205781175095051 : Int) * 1000918416844884449 * (346996749850000000000 : Int) = (8277866205781175095051 : Int) * 5004592084224422245000 * (69399349970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G039082P04U / q11EdgeS000G039082Y) = N3.frac (8277866205781175095051) (346996749850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G039082P04AtanArgument = N3.frac (8277866205781175095051) (346996749850000000000) := rfl
  have hInt10 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8277866205781175095051 : Int) * 346996749850000000000 = (8277866205781175095051 : Int) * 346996749850000000000 := rfl
  have hBridge13 : (q11EdgeS000G039082P04U / q11EdgeS000G039082Y) = q11EdgeS000G039082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G039082P04LogK : Int := 2
def q11EdgeS000G039082P04LogDown : Rat := ((376679283401 : Rat) / 549755813888)
def q11EdgeS000G039082P04LogUp : Rat := ((753358566803 : Rat) / 1099511627776)
def q11EdgeS000G039082P04LogY : Rat := ((-173076530487 : Rat) / 926435097289)
theorem q11EdgeS000G039082P04LogK_exact : logRed q11EdgeS000G039082P04LogArgument = q11EdgeS000G039082P04LogK := by
  have hBridge1 : q11EdgeS000G039082P04LogArgument = N3.frac (68643475665220491339653405832037938884692601) (25045941929481746637651382504050840025000000) := rfl
  have hInt2 : (25045941929481746637651382504050840025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11667580996046974965167190133593461209067401 : Int) * 68643475665220491339653405832037938884692601 + (-31977368406791317929025131678386019612317671 : Int) * 25045941929481746637651382504050840025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G039082P04LogArgument.num = (68643475665220491339653405832037938884692601 : Int) ∧ q11EdgeS000G039082P04LogArgument.den = (25045941929481746637651382504050840025000000 : Nat) := N3.canonical hInt2 (11667580996046974965167190133593461209067401) (-31977368406791317929025131678386019612317671) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68643475665220491339653405832037938884692601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68643475665220491339653405832037938884692601 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68643475665220491339653405832037938884692601 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25045941929481746637651382504050840025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25045941929481746637651382504050840025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25045941929481746637651382504050840025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50091883858963493275302765008101680050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68643475665220491339653405832037938884692601 : Int) * 1 * (50091883858963493275302765008101680050000000 : Int) = (68643475665220491339653405832037938884692601 : Int) * 25045941929481746637651382504050840025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G039082P04LogArgument / pow2z (1 : Int)) = N3.frac (68643475665220491339653405832037938884692601) (50091883858963493275302765008101680050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50091883858963493275302765008101680050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50091883858963493275302765008101680049999999 rfl
  have hInt41 : (4 : Int) * 50091883858963493275302765008101680050000000 < (68643475665220491339653405832037938884692601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5562891559807500917749157463707096454077802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G039082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G039082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G039082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68643475665220491339653405832037938884692601 : Int) - (Nat.log2 25045941929481746637651382504050840025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G039082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G039082P04LogDown_exact : rdn (q11EdgeS000G039082P04LogArgument / pow2z q11EdgeS000G039082P04LogK) = q11EdgeS000G039082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G039082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G039082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P04LogArgument = N3.frac (68643475665220491339653405832037938884692601) (25045941929481746637651382504050840025000000) := rfl
  have hInt10 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100183767717926986550605530016203360100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68643475665220491339653405832037938884692601 : Int) * 1 * (100183767717926986550605530016203360100000000 : Int) = (68643475665220491339653405832037938884692601 : Int) * 25045941929481746637651382504050840025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P04LogArgument / pow2z q11EdgeS000G039082P04LogK) = N3.frac (68643475665220491339653405832037938884692601) (100183767717926986550605530016203360100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100183767717926986550605530016203360100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753358566802 : Int) * 100183767717926986550605530016203360100000000 ≤ (68643475665220491339653405832037938884692601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66878072569915403783810632183656294693285376 rfl
  have hInt18 : (68643475665220491339653405832037938884692601 : Int) * 1099511627776 < ((753358566802 : Int)+1) * 100183767717926986550605530016203360100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33305695148011582766794897832547065406714623 rfl
  have hBridge19 : (rdn (q11EdgeS000G039082P04LogArgument / pow2z q11EdgeS000G039082P04LogK)) = N3.frac (753358566802) 1099511627776 := root129_rdn_cert (753358566802 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082P04LogDown = N3.frac (376679283401) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753358566802 : Int) * 549755813888 = (376679283401 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G039082P04LogArgument / pow2z q11EdgeS000G039082P04LogK)) = q11EdgeS000G039082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082P04LogUp_exact : rup (q11EdgeS000G039082P04LogArgument / pow2z q11EdgeS000G039082P04LogK) = q11EdgeS000G039082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G039082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G039082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P04LogArgument = N3.frac (68643475665220491339653405832037938884692601) (25045941929481746637651382504050840025000000) := rfl
  have hInt10 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100183767717926986550605530016203360100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68643475665220491339653405832037938884692601 : Int) * 1 * (100183767717926986550605530016203360100000000 : Int) = (68643475665220491339653405832037938884692601 : Int) * 25045941929481746637651382504050840025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P04LogArgument / pow2z q11EdgeS000G039082P04LogK) = N3.frac (68643475665220491339653405832037938884692601) (100183767717926986550605530016203360100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100183767717926986550605530016203360100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753358566803 : Int)-1) * 100183767717926986550605530016203360100000000 < (68643475665220491339653405832037938884692601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66878072569915403783810632183656294693285375 rfl
  have hInt18 : (68643475665220491339653405832037938884692601 : Int) * 1099511627776 ≤ (753358566803 : Int) * 100183767717926986550605530016203360100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33305695148011582766794897832547065406714624 rfl
  have hBridge19 : (rup (q11EdgeS000G039082P04LogArgument / pow2z q11EdgeS000G039082P04LogK)) = N3.frac (753358566803) 1099511627776 := root129_rup_cert (753358566803 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082P04LogUp = N3.frac (753358566803) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753358566803 : Int) * 1099511627776 = (753358566803 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G039082P04LogArgument / pow2z q11EdgeS000G039082P04LogK)) = q11EdgeS000G039082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082P04LogY_exact : logCoordinate q11EdgeS000G039082P04LogDown = q11EdgeS000G039082P04LogY := by
  have hBridge1 : q11EdgeS000G039082P04LogDown = N3.frac (376679283401) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((376679283401 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-173076530487 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G039082P04LogDown - (1 : Rat)) = N3.frac (-173076530487) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((376679283401 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (926435097289 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G039082P04LogDown + (1 : Rat)) = N3.frac (926435097289) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-173076530487 : Int) * 549755813888 * (926435097289 : Int) = (-173076530487 : Int) * 549755813888 * (926435097289 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G039082P04LogDown - (1 : Rat)) / (q11EdgeS000G039082P04LogDown + (1 : Rat))) = N3.frac (-173076530487) (926435097289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G039082P04LogDown = ((q11EdgeS000G039082P04LogDown - (1 : Rat)) / (q11EdgeS000G039082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G039082P04LogDown = N3.frac (-173076530487) (926435097289) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G039082P04LogY = N3.frac (-173076530487) (926435097289) := rfl
  have hInt23 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-173076530487 : Int) * 926435097289 = (-173076530487 : Int) * 926435097289 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G039082P04LogDown = q11EdgeS000G039082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G039082P04LogH0 : Rat := ((25920496294649218319468694097204317735360164725021792830811935043055378813340418703749549109124018592729467739874466136276 : Rat) / 25616080867640635374332069378082632869843060554165403433731173500674459691776124022853455649098301572814522175691587238055)
def q11EdgeS000G039082P04LogH1 : Rat := ((30486779588642169766261573695833564655791507925615591073753383832345066168997009615218842853171927 : Rat) / 89537289077551661362055539559956197032946363596688387381752575479199287312489907281763342162459365)
def q11EdgeS000G039082P04LogH2 : Rat := ((7132990325657109062650424914786683351710985723107246943605149876717774496 : Rat) / 34773842852771731544963988470527580231423564439067098195317900254795126855)
def q11EdgeS000G039082P04LogH3 : Rat := ((8329374529138625293770386729582909605756426861975 : Rat) / 56721893958036077713797411994140884760652882766957)
def q11EdgeS000G039082P04LogH4 : Rat := ((9710701253026424810759252 : Rat) / 84969916959399010619802579)
def q11EdgeS000G039082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082P04LogP1 : Rat := ((29955485405417440457169 : Rat) / 858281989488878895149521)
def q11EdgeS000G039082P04LogP2 : Rat := ((897331105874177277069539270772171463723494561 : Rat) / 736647973480988022257109246677154347540946529441)
def q11EdgeS000G039082P04LogP3 : Rat := ((26879988845841009496707305699621785415521962413091973673550124957809 : Rat) / 632251688232213300817527063100501458753155717073947239914870913723547761)
def q11EdgeS000G039082P04LogP4 : Rat := ((805203113569373949761587583110487675326142363016582702919156150630705016803269865796582721 : Rat) / 542650236833646432497306300363370891108765839979929620495470154419389620075696407768262679772481)
def q11EdgeS000G039082P04LogP5 : Rat := ((24120250116924063162912741764481034419913511928522139839465053206568735930077609951048981197502893772412165976849 : Rat) / 465746924866193370442401261419684233997146555530280062431475881830444721668656800415517375438150937687536766830756131601)
def q11EdgeS000G039082P04LogP6 : Rat := ((722533800352537085805770179845228901012842050671417084317347061242042659361687907926404554617534107266955322621493964994118354030080481 : Rat) / 399742197272483846889789548338520436878392004579206769282918102154437004011561255834131697405108842093106061498915195198522928933872948448113121)
theorem q11EdgeS000G039082P04LogH6_exact : hsum (q11EdgeS000G039082P04LogY ^ 2) 6 0 = q11EdgeS000G039082P04LogH6 := by
  have hBridge1 : q11EdgeS000G039082P04LogY = N3.frac (-173076530487) (926435097289) := rfl
  have hInt2 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173076530487 : Int) * (-173076530487 : Int) * (858281989488878895149521 : Int) = (29955485405417440457169 : Int) * 926435097289 * 926435097289 := rfl
  have hBridge6 : (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) = N3.frac (29955485405417440457169) (858281989488878895149521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P04LogY ^ 2) = (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) := pow_two q11EdgeS000G039082P04LogY
  have hBridge8 : (q11EdgeS000G039082P04LogY ^ 2) = N3.frac (29955485405417440457169) (858281989488878895149521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G039082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G039082P04LogH5_exact : hsum (q11EdgeS000G039082P04LogY ^ 2) 5 1 = q11EdgeS000G039082P04LogH5 := by
  have hBridge1 : q11EdgeS000G039082P04LogY = N3.frac (-173076530487) (926435097289) := rfl
  have hInt2 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173076530487 : Int) * (-173076530487 : Int) * (858281989488878895149521 : Int) = (29955485405417440457169 : Int) * 926435097289 * 926435097289 := rfl
  have hBridge6 : (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) = N3.frac (29955485405417440457169) (858281989488878895149521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P04LogY ^ 2) = (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) := pow_two q11EdgeS000G039082P04LogY
  have hBridge8 : (q11EdgeS000G039082P04LogY ^ 2) = N3.frac (29955485405417440457169) (858281989488878895149521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29955485405417440457169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 858281989488878895149521 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G039082P04LogY ^ 2) * q11EdgeS000G039082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082P04LogY ^ 2) * q11EdgeS000G039082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082P04LogY ^ 2) * q11EdgeS000G039082P04LogH6)) = q11EdgeS000G039082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P04LogY ^ 2) 5 0 q11EdgeS000G039082P04LogH6 q11EdgeS000G039082P04LogH5 q11EdgeS000G039082P04LogH6_exact hBridge32
theorem q11EdgeS000G039082P04LogH4_exact : hsum (q11EdgeS000G039082P04LogY ^ 2) 4 2 = q11EdgeS000G039082P04LogH4 := by
  have hBridge1 : q11EdgeS000G039082P04LogY = N3.frac (-173076530487) (926435097289) := rfl
  have hInt2 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173076530487 : Int) * (-173076530487 : Int) * (858281989488878895149521 : Int) = (29955485405417440457169 : Int) * 926435097289 * 926435097289 := rfl
  have hBridge6 : (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) = N3.frac (29955485405417440457169) (858281989488878895149521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P04LogY ^ 2) = (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) := pow_two q11EdgeS000G039082P04LogY
  have hBridge8 : (q11EdgeS000G039082P04LogY ^ 2) = N3.frac (29955485405417440457169) (858281989488878895149521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P04LogH4 = N3.frac (9710701253026424810759252) (84969916959399010619802579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9441101884377667846644731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29955485405417440457169 : Int) * (1 : Int) * (9441101884377667846644731 : Int) = (29955485405417440457169 : Int) * 858281989488878895149521 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G039082P04LogY ^ 2) * q11EdgeS000G039082P04LogH5) = N3.frac (29955485405417440457169) (9441101884377667846644731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9441101884377667846644731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84969916959399010619802579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9441101884377667846644731 + (29955485405417440457169 : Int) * 9) * (84969916959399010619802579 : Int) = (9710701253026424810759252 : Int) * 9 * 9441101884377667846644731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082P04LogY ^ 2) * q11EdgeS000G039082P04LogH5)) = N3.frac (9710701253026424810759252) (84969916959399010619802579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84969916959399010619802579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84969916959399010619802579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9710701253026424810759252 : Int) * 84969916959399010619802579 = (9710701253026424810759252 : Int) * 84969916959399010619802579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082P04LogY ^ 2) * q11EdgeS000G039082P04LogH5)) = q11EdgeS000G039082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P04LogY ^ 2) 4 1 q11EdgeS000G039082P04LogH5 q11EdgeS000G039082P04LogH4 q11EdgeS000G039082P04LogH5_exact hBridge32
theorem q11EdgeS000G039082P04LogH3_exact : hsum (q11EdgeS000G039082P04LogY ^ 2) 3 3 = q11EdgeS000G039082P04LogH3 := by
  have hBridge1 : q11EdgeS000G039082P04LogY = N3.frac (-173076530487) (926435097289) := rfl
  have hInt2 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173076530487 : Int) * (-173076530487 : Int) * (858281989488878895149521 : Int) = (29955485405417440457169 : Int) * 926435097289 * 926435097289 := rfl
  have hBridge6 : (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) = N3.frac (29955485405417440457169) (858281989488878895149521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P04LogY ^ 2) = (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) := pow_two q11EdgeS000G039082P04LogY
  have hBridge8 : (q11EdgeS000G039082P04LogY ^ 2) = N3.frac (29955485405417440457169) (858281989488878895149521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P04LogH3 = N3.frac (8329374529138625293770386729582909605756426861975) (56721893958036077713797411994140884760652882766957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P04LogH4 = N3.frac (9710701253026424810759252) (84969916959399010619802579) := rfl
  have hInt19 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84969916959399010619802579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8103127708290868244828201713448697822950411823851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29955485405417440457169 : Int) * (9710701253026424810759252 : Int) * (8103127708290868244828201713448697822950411823851 : Int) = (32320974406822435563169288019173111829430719732 : Int) * 858281989488878895149521 * 84969916959399010619802579 := rfl
  have hBridge23 : ((q11EdgeS000G039082P04LogY ^ 2) * q11EdgeS000G039082P04LogH4) = N3.frac (32320974406822435563169288019173111829430719732) (8103127708290868244828201713448697822950411823851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8103127708290868244828201713448697822950411823851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56721893958036077713797411994140884760652882766957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8103127708290868244828201713448697822950411823851 + (32320974406822435563169288019173111829430719732 : Int) * 7) * (56721893958036077713797411994140884760652882766957 : Int) = (8329374529138625293770386729582909605756426861975 : Int) * 7 * 8103127708290868244828201713448697822950411823851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082P04LogY ^ 2) * q11EdgeS000G039082P04LogH4)) = N3.frac (8329374529138625293770386729582909605756426861975) (56721893958036077713797411994140884760652882766957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56721893958036077713797411994140884760652882766957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56721893958036077713797411994140884760652882766957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8329374529138625293770386729582909605756426861975 : Int) * 56721893958036077713797411994140884760652882766957 = (8329374529138625293770386729582909605756426861975 : Int) * 56721893958036077713797411994140884760652882766957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082P04LogY ^ 2) * q11EdgeS000G039082P04LogH4)) = q11EdgeS000G039082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P04LogY ^ 2) 3 2 q11EdgeS000G039082P04LogH4 q11EdgeS000G039082P04LogH3 q11EdgeS000G039082P04LogH4_exact hBridge32
theorem q11EdgeS000G039082P04LogH2_exact : hsum (q11EdgeS000G039082P04LogY ^ 2) 2 4 = q11EdgeS000G039082P04LogH2 := by
  have hBridge1 : q11EdgeS000G039082P04LogY = N3.frac (-173076530487) (926435097289) := rfl
  have hInt2 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173076530487 : Int) * (-173076530487 : Int) * (858281989488878895149521 : Int) = (29955485405417440457169 : Int) * 926435097289 * 926435097289 := rfl
  have hBridge6 : (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) = N3.frac (29955485405417440457169) (858281989488878895149521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P04LogY ^ 2) = (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) := pow_two q11EdgeS000G039082P04LogY
  have hBridge8 : (q11EdgeS000G039082P04LogY ^ 2) = N3.frac (29955485405417440457169) (858281989488878895149521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P04LogH2 = N3.frac (7132990325657109062650424914786683351710985723107246943605149876717774496) (34773842852771731544963988470527580231423564439067098195317900254795126855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P04LogH3 = N3.frac (8329374529138625293770386729582909605756426861975) (56721893958036077713797411994140884760652882766957) := rfl
  have hInt19 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56721893958036077713797411994140884760652882766957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6954768570554346308992797694105516046284712887813419639063580050959025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29955485405417440457169 : Int) * (8329374529138625293770386729582909605756426861975 : Int) * (6954768570554346308992797694105516046284712887813419639063580050959025371 : Int) = (35644351020552550731525444136233461085254567058765460908313965151749825 : Int) * 858281989488878895149521 * 56721893958036077713797411994140884760652882766957 := rfl
  have hBridge23 : ((q11EdgeS000G039082P04LogY ^ 2) * q11EdgeS000G039082P04LogH3) = N3.frac (35644351020552550731525444136233461085254567058765460908313965151749825) (6954768570554346308992797694105516046284712887813419639063580050959025371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6954768570554346308992797694105516046284712887813419639063580050959025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34773842852771731544963988470527580231423564439067098195317900254795126855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6954768570554346308992797694105516046284712887813419639063580050959025371 + (35644351020552550731525444136233461085254567058765460908313965151749825 : Int) * 5) * (34773842852771731544963988470527580231423564439067098195317900254795126855 : Int) = (7132990325657109062650424914786683351710985723107246943605149876717774496 : Int) * 5 * 6954768570554346308992797694105516046284712887813419639063580050959025371 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082P04LogY ^ 2) * q11EdgeS000G039082P04LogH3)) = N3.frac (7132990325657109062650424914786683351710985723107246943605149876717774496) (34773842852771731544963988470527580231423564439067098195317900254795126855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34773842852771731544963988470527580231423564439067098195317900254795126855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34773842852771731544963988470527580231423564439067098195317900254795126855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7132990325657109062650424914786683351710985723107246943605149876717774496 : Int) * 34773842852771731544963988470527580231423564439067098195317900254795126855 = (7132990325657109062650424914786683351710985723107246943605149876717774496 : Int) * 34773842852771731544963988470527580231423564439067098195317900254795126855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082P04LogY ^ 2) * q11EdgeS000G039082P04LogH3)) = q11EdgeS000G039082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P04LogY ^ 2) 2 3 q11EdgeS000G039082P04LogH3 q11EdgeS000G039082P04LogH2 q11EdgeS000G039082P04LogH3_exact hBridge32
theorem q11EdgeS000G039082P04LogH1_exact : hsum (q11EdgeS000G039082P04LogY ^ 2) 1 5 = q11EdgeS000G039082P04LogH1 := by
  have hBridge1 : q11EdgeS000G039082P04LogY = N3.frac (-173076530487) (926435097289) := rfl
  have hInt2 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173076530487 : Int) * (-173076530487 : Int) * (858281989488878895149521 : Int) = (29955485405417440457169 : Int) * 926435097289 * 926435097289 := rfl
  have hBridge6 : (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) = N3.frac (29955485405417440457169) (858281989488878895149521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P04LogY ^ 2) = (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) := pow_two q11EdgeS000G039082P04LogY
  have hBridge8 : (q11EdgeS000G039082P04LogY ^ 2) = N3.frac (29955485405417440457169) (858281989488878895149521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P04LogH1 = N3.frac (30486779588642169766261573695833564655791507925615591073753383832345066168997009615218842853171927) (89537289077551661362055539559956197032946363596688387381752575479199287312489907281763342162459365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P04LogH2 = N3.frac (7132990325657109062650424914786683351710985723107246943605149876717774496) (34773842852771731544963988470527580231423564439067098195317900254795126855) := rfl
  have hInt19 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34773842852771731544963988470527580231423564439067098195317900254795126855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29845763025850553787351846519985399010982121198896129127250858493066429104163302427254447387486455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29955485405417440457169 : Int) * (7132990325657109062650424914786683351710985723107246943605149876717774496 : Int) * (29845763025850553787351846519985399010982121198896129127250858493066429104163302427254447387486455 : Int) = (213672187597205326303242391949388548269795575573153982167508446426212354944569062654798488561824 : Int) * 858281989488878895149521 * 34773842852771731544963988470527580231423564439067098195317900254795126855 := rfl
  have hBridge23 : ((q11EdgeS000G039082P04LogY ^ 2) * q11EdgeS000G039082P04LogH2) = N3.frac (213672187597205326303242391949388548269795575573153982167508446426212354944569062654798488561824) (29845763025850553787351846519985399010982121198896129127250858493066429104163302427254447387486455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29845763025850553787351846519985399010982121198896129127250858493066429104163302427254447387486455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89537289077551661362055539559956197032946363596688387381752575479199287312489907281763342162459365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29845763025850553787351846519985399010982121198896129127250858493066429104163302427254447387486455 + (213672187597205326303242391949388548269795575573153982167508446426212354944569062654798488561824 : Int) * 3) * (89537289077551661362055539559956197032946363596688387381752575479199287312489907281763342162459365 : Int) = (30486779588642169766261573695833564655791507925615591073753383832345066168997009615218842853171927 : Int) * 3 * 29845763025850553787351846519985399010982121198896129127250858493066429104163302427254447387486455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082P04LogY ^ 2) * q11EdgeS000G039082P04LogH2)) = N3.frac (30486779588642169766261573695833564655791507925615591073753383832345066168997009615218842853171927) (89537289077551661362055539559956197032946363596688387381752575479199287312489907281763342162459365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89537289077551661362055539559956197032946363596688387381752575479199287312489907281763342162459365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89537289077551661362055539559956197032946363596688387381752575479199287312489907281763342162459365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30486779588642169766261573695833564655791507925615591073753383832345066168997009615218842853171927 : Int) * 89537289077551661362055539559956197032946363596688387381752575479199287312489907281763342162459365 = (30486779588642169766261573695833564655791507925615591073753383832345066168997009615218842853171927 : Int) * 89537289077551661362055539559956197032946363596688387381752575479199287312489907281763342162459365 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082P04LogY ^ 2) * q11EdgeS000G039082P04LogH2)) = q11EdgeS000G039082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P04LogY ^ 2) 1 4 q11EdgeS000G039082P04LogH2 q11EdgeS000G039082P04LogH1 q11EdgeS000G039082P04LogH2_exact hBridge32
theorem q11EdgeS000G039082P04LogH0_exact : hsum (q11EdgeS000G039082P04LogY ^ 2) 0 6 = q11EdgeS000G039082P04LogH0 := by
  have hBridge1 : q11EdgeS000G039082P04LogY = N3.frac (-173076530487) (926435097289) := rfl
  have hInt2 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173076530487 : Int) * (-173076530487 : Int) * (858281989488878895149521 : Int) = (29955485405417440457169 : Int) * 926435097289 * 926435097289 := rfl
  have hBridge6 : (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) = N3.frac (29955485405417440457169) (858281989488878895149521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P04LogY ^ 2) = (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) := pow_two q11EdgeS000G039082P04LogY
  have hBridge8 : (q11EdgeS000G039082P04LogY ^ 2) = N3.frac (29955485405417440457169) (858281989488878895149521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P04LogH0 = N3.frac (25920496294649218319468694097204317735360164725021792830811935043055378813340418703749549109124018592729467739874466136276) (25616080867640635374332069378082632869843060554165403433731173500674459691776124022853455649098301572814522175691587238055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P04LogH1 = N3.frac (30486779588642169766261573695833564655791507925615591073753383832345066168997009615218842853171927) (89537289077551661362055539559956197032946363596688387381752575479199287312489907281763342162459365) := rfl
  have hInt19 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89537289077551661362055539559956197032946363596688387381752575479199287312489907281763342162459365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25616080867640635374332069378082632869843060554165403433731173500674459691776124022853455649098301572814522175691587238055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29955485405417440457169 : Int) * (30486779588642169766261573695833564655791507925615591073753383832345066168997009615218842853171927 : Int) * (25616080867640635374332069378082632869843060554165403433731173500674459691776124022853455649098301572814522175691587238055 : Int) = (304415427008582945136624719121684865517104170856389397080761542380919121564294680896093460025717019914945564182878898221 : Int) * 858281989488878895149521 * 89537289077551661362055539559956197032946363596688387381752575479199287312489907281763342162459365 := rfl
  have hBridge23 : ((q11EdgeS000G039082P04LogY ^ 2) * q11EdgeS000G039082P04LogH1) = N3.frac (304415427008582945136624719121684865517104170856389397080761542380919121564294680896093460025717019914945564182878898221) (25616080867640635374332069378082632869843060554165403433731173500674459691776124022853455649098301572814522175691587238055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25616080867640635374332069378082632869843060554165403433731173500674459691776124022853455649098301572814522175691587238055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25616080867640635374332069378082632869843060554165403433731173500674459691776124022853455649098301572814522175691587238055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25616080867640635374332069378082632869843060554165403433731173500674459691776124022853455649098301572814522175691587238055 + (304415427008582945136624719121684865517104170856389397080761542380919121564294680896093460025717019914945564182878898221 : Int) * 1) * (25616080867640635374332069378082632869843060554165403433731173500674459691776124022853455649098301572814522175691587238055 : Int) = (25920496294649218319468694097204317735360164725021792830811935043055378813340418703749549109124018592729467739874466136276 : Int) * 1 * 25616080867640635374332069378082632869843060554165403433731173500674459691776124022853455649098301572814522175691587238055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082P04LogY ^ 2) * q11EdgeS000G039082P04LogH1)) = N3.frac (25920496294649218319468694097204317735360164725021792830811935043055378813340418703749549109124018592729467739874466136276) (25616080867640635374332069378082632869843060554165403433731173500674459691776124022853455649098301572814522175691587238055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25616080867640635374332069378082632869843060554165403433731173500674459691776124022853455649098301572814522175691587238055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25616080867640635374332069378082632869843060554165403433731173500674459691776124022853455649098301572814522175691587238055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25920496294649218319468694097204317735360164725021792830811935043055378813340418703749549109124018592729467739874466136276 : Int) * 25616080867640635374332069378082632869843060554165403433731173500674459691776124022853455649098301572814522175691587238055 = (25920496294649218319468694097204317735360164725021792830811935043055378813340418703749549109124018592729467739874466136276 : Int) * 25616080867640635374332069378082632869843060554165403433731173500674459691776124022853455649098301572814522175691587238055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082P04LogY ^ 2) * q11EdgeS000G039082P04LogH1)) = q11EdgeS000G039082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P04LogY ^ 2) 0 5 q11EdgeS000G039082P04LogH1 q11EdgeS000G039082P04LogH0 q11EdgeS000G039082P04LogH1_exact hBridge32
theorem q11EdgeS000G039082P04LogP0_exact : (q11EdgeS000G039082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G039082P04LogP0 := by
  have hBridge1 : q11EdgeS000G039082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G039082P04LogP1_exact : (q11EdgeS000G039082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G039082P04LogP1 := by
  have hBridge1 : q11EdgeS000G039082P04LogP1 = N3.frac (29955485405417440457169) (858281989488878895149521) := rfl
  have hBridge2 : q11EdgeS000G039082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082P04LogY = N3.frac (-173076530487) (926435097289) := rfl
  have hInt4 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173076530487 : Int) * (-173076530487 : Int) * (858281989488878895149521 : Int) = (29955485405417440457169 : Int) * 926435097289 * 926435097289 := rfl
  have hBridge8 : (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) = N3.frac (29955485405417440457169) (858281989488878895149521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P04LogY ^ 2) = (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) := pow_two q11EdgeS000G039082P04LogY
  have hBridge10 : (q11EdgeS000G039082P04LogY ^ 2) = N3.frac (29955485405417440457169) (858281989488878895149521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29955485405417440457169 : Int) * (858281989488878895149521 : Int) = (29955485405417440457169 : Int) * 1 * 858281989488878895149521 := rfl
  have hBridge15 : (q11EdgeS000G039082P04LogP0 * (q11EdgeS000G039082P04LogY ^ 2)) = N3.frac (29955485405417440457169) (858281989488878895149521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29955485405417440457169 : Int) * 858281989488878895149521 = (29955485405417440457169 : Int) * 858281989488878895149521 := rfl
  have hBridge19 : (q11EdgeS000G039082P04LogP0 * (q11EdgeS000G039082P04LogY ^ 2)) = q11EdgeS000G039082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P04LogY ^ 2) 0 q11EdgeS000G039082P04LogP0 q11EdgeS000G039082P04LogP1 q11EdgeS000G039082P04LogP0_exact hBridge19
theorem q11EdgeS000G039082P04LogP2_exact : (q11EdgeS000G039082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G039082P04LogP2 := by
  have hBridge1 : q11EdgeS000G039082P04LogP2 = N3.frac (897331105874177277069539270772171463723494561) (736647973480988022257109246677154347540946529441) := rfl
  have hBridge2 : q11EdgeS000G039082P04LogP1 = N3.frac (29955485405417440457169) (858281989488878895149521) := rfl
  have hBridge3 : q11EdgeS000G039082P04LogY = N3.frac (-173076530487) (926435097289) := rfl
  have hInt4 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173076530487 : Int) * (-173076530487 : Int) * (858281989488878895149521 : Int) = (29955485405417440457169 : Int) * 926435097289 * 926435097289 := rfl
  have hBridge8 : (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) = N3.frac (29955485405417440457169) (858281989488878895149521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P04LogY ^ 2) = (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) := pow_two q11EdgeS000G039082P04LogY
  have hBridge10 : (q11EdgeS000G039082P04LogY ^ 2) = N3.frac (29955485405417440457169) (858281989488878895149521) := hBridge9.trans hBridge8
  have hInt11 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (736647973480988022257109246677154347540946529441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29955485405417440457169 : Int) * (29955485405417440457169 : Int) * (736647973480988022257109246677154347540946529441 : Int) = (897331105874177277069539270772171463723494561 : Int) * 858281989488878895149521 * 858281989488878895149521 := rfl
  have hBridge15 : (q11EdgeS000G039082P04LogP1 * (q11EdgeS000G039082P04LogY ^ 2)) = N3.frac (897331105874177277069539270772171463723494561) (736647973480988022257109246677154347540946529441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (736647973480988022257109246677154347540946529441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (736647973480988022257109246677154347540946529441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (897331105874177277069539270772171463723494561 : Int) * 736647973480988022257109246677154347540946529441 = (897331105874177277069539270772171463723494561 : Int) * 736647973480988022257109246677154347540946529441 := rfl
  have hBridge19 : (q11EdgeS000G039082P04LogP1 * (q11EdgeS000G039082P04LogY ^ 2)) = q11EdgeS000G039082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P04LogY ^ 2) 1 q11EdgeS000G039082P04LogP1 q11EdgeS000G039082P04LogP2 q11EdgeS000G039082P04LogP1_exact hBridge19
theorem q11EdgeS000G039082P04LogP3_exact : (q11EdgeS000G039082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G039082P04LogP3 := by
  have hBridge1 : q11EdgeS000G039082P04LogP3 = N3.frac (26879988845841009496707305699621785415521962413091973673550124957809) (632251688232213300817527063100501458753155717073947239914870913723547761) := rfl
  have hBridge2 : q11EdgeS000G039082P04LogP2 = N3.frac (897331105874177277069539270772171463723494561) (736647973480988022257109246677154347540946529441) := rfl
  have hBridge3 : q11EdgeS000G039082P04LogY = N3.frac (-173076530487) (926435097289) := rfl
  have hInt4 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173076530487 : Int) * (-173076530487 : Int) * (858281989488878895149521 : Int) = (29955485405417440457169 : Int) * 926435097289 * 926435097289 := rfl
  have hBridge8 : (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) = N3.frac (29955485405417440457169) (858281989488878895149521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P04LogY ^ 2) = (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) := pow_two q11EdgeS000G039082P04LogY
  have hBridge10 : (q11EdgeS000G039082P04LogY ^ 2) = N3.frac (29955485405417440457169) (858281989488878895149521) := hBridge9.trans hBridge8
  have hInt11 : (736647973480988022257109246677154347540946529441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (632251688232213300817527063100501458753155717073947239914870913723547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (897331105874177277069539270772171463723494561 : Int) * (29955485405417440457169 : Int) * (632251688232213300817527063100501458753155717073947239914870913723547761 : Int) = (26879988845841009496707305699621785415521962413091973673550124957809 : Int) * 736647973480988022257109246677154347540946529441 * 858281989488878895149521 := rfl
  have hBridge15 : (q11EdgeS000G039082P04LogP2 * (q11EdgeS000G039082P04LogY ^ 2)) = N3.frac (26879988845841009496707305699621785415521962413091973673550124957809) (632251688232213300817527063100501458753155717073947239914870913723547761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (632251688232213300817527063100501458753155717073947239914870913723547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (632251688232213300817527063100501458753155717073947239914870913723547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26879988845841009496707305699621785415521962413091973673550124957809 : Int) * 632251688232213300817527063100501458753155717073947239914870913723547761 = (26879988845841009496707305699621785415521962413091973673550124957809 : Int) * 632251688232213300817527063100501458753155717073947239914870913723547761 := rfl
  have hBridge19 : (q11EdgeS000G039082P04LogP2 * (q11EdgeS000G039082P04LogY ^ 2)) = q11EdgeS000G039082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P04LogY ^ 2) 2 q11EdgeS000G039082P04LogP2 q11EdgeS000G039082P04LogP3 q11EdgeS000G039082P04LogP2_exact hBridge19
theorem q11EdgeS000G039082P04LogP4_exact : (q11EdgeS000G039082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G039082P04LogP4 := by
  have hBridge1 : q11EdgeS000G039082P04LogP4 = N3.frac (805203113569373949761587583110487675326142363016582702919156150630705016803269865796582721) (542650236833646432497306300363370891108765839979929620495470154419389620075696407768262679772481) := rfl
  have hBridge2 : q11EdgeS000G039082P04LogP3 = N3.frac (26879988845841009496707305699621785415521962413091973673550124957809) (632251688232213300817527063100501458753155717073947239914870913723547761) := rfl
  have hBridge3 : q11EdgeS000G039082P04LogY = N3.frac (-173076530487) (926435097289) := rfl
  have hInt4 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173076530487 : Int) * (-173076530487 : Int) * (858281989488878895149521 : Int) = (29955485405417440457169 : Int) * 926435097289 * 926435097289 := rfl
  have hBridge8 : (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) = N3.frac (29955485405417440457169) (858281989488878895149521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P04LogY ^ 2) = (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) := pow_two q11EdgeS000G039082P04LogY
  have hBridge10 : (q11EdgeS000G039082P04LogY ^ 2) = N3.frac (29955485405417440457169) (858281989488878895149521) := hBridge9.trans hBridge8
  have hInt11 : (632251688232213300817527063100501458753155717073947239914870913723547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (542650236833646432497306300363370891108765839979929620495470154419389620075696407768262679772481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26879988845841009496707305699621785415521962413091973673550124957809 : Int) * (29955485405417440457169 : Int) * (542650236833646432497306300363370891108765839979929620495470154419389620075696407768262679772481 : Int) = (805203113569373949761587583110487675326142363016582702919156150630705016803269865796582721 : Int) * 632251688232213300817527063100501458753155717073947239914870913723547761 * 858281989488878895149521 := rfl
  have hBridge15 : (q11EdgeS000G039082P04LogP3 * (q11EdgeS000G039082P04LogY ^ 2)) = N3.frac (805203113569373949761587583110487675326142363016582702919156150630705016803269865796582721) (542650236833646432497306300363370891108765839979929620495470154419389620075696407768262679772481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (542650236833646432497306300363370891108765839979929620495470154419389620075696407768262679772481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (542650236833646432497306300363370891108765839979929620495470154419389620075696407768262679772481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (805203113569373949761587583110487675326142363016582702919156150630705016803269865796582721 : Int) * 542650236833646432497306300363370891108765839979929620495470154419389620075696407768262679772481 = (805203113569373949761587583110487675326142363016582702919156150630705016803269865796582721 : Int) * 542650236833646432497306300363370891108765839979929620495470154419389620075696407768262679772481 := rfl
  have hBridge19 : (q11EdgeS000G039082P04LogP3 * (q11EdgeS000G039082P04LogY ^ 2)) = q11EdgeS000G039082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P04LogY ^ 2) 3 q11EdgeS000G039082P04LogP3 q11EdgeS000G039082P04LogP4 q11EdgeS000G039082P04LogP3_exact hBridge19
theorem q11EdgeS000G039082P04LogP5_exact : (q11EdgeS000G039082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G039082P04LogP5 := by
  have hBridge1 : q11EdgeS000G039082P04LogP5 = N3.frac (24120250116924063162912741764481034419913511928522139839465053206568735930077609951048981197502893772412165976849) (465746924866193370442401261419684233997146555530280062431475881830444721668656800415517375438150937687536766830756131601) := rfl
  have hBridge2 : q11EdgeS000G039082P04LogP4 = N3.frac (805203113569373949761587583110487675326142363016582702919156150630705016803269865796582721) (542650236833646432497306300363370891108765839979929620495470154419389620075696407768262679772481) := rfl
  have hBridge3 : q11EdgeS000G039082P04LogY = N3.frac (-173076530487) (926435097289) := rfl
  have hInt4 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173076530487 : Int) * (-173076530487 : Int) * (858281989488878895149521 : Int) = (29955485405417440457169 : Int) * 926435097289 * 926435097289 := rfl
  have hBridge8 : (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) = N3.frac (29955485405417440457169) (858281989488878895149521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P04LogY ^ 2) = (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) := pow_two q11EdgeS000G039082P04LogY
  have hBridge10 : (q11EdgeS000G039082P04LogY ^ 2) = N3.frac (29955485405417440457169) (858281989488878895149521) := hBridge9.trans hBridge8
  have hInt11 : (542650236833646432497306300363370891108765839979929620495470154419389620075696407768262679772481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (465746924866193370442401261419684233997146555530280062431475881830444721668656800415517375438150937687536766830756131601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (805203113569373949761587583110487675326142363016582702919156150630705016803269865796582721 : Int) * (29955485405417440457169 : Int) * (465746924866193370442401261419684233997146555530280062431475881830444721668656800415517375438150937687536766830756131601 : Int) = (24120250116924063162912741764481034419913511928522139839465053206568735930077609951048981197502893772412165976849 : Int) * 542650236833646432497306300363370891108765839979929620495470154419389620075696407768262679772481 * 858281989488878895149521 := rfl
  have hBridge15 : (q11EdgeS000G039082P04LogP4 * (q11EdgeS000G039082P04LogY ^ 2)) = N3.frac (24120250116924063162912741764481034419913511928522139839465053206568735930077609951048981197502893772412165976849) (465746924866193370442401261419684233997146555530280062431475881830444721668656800415517375438150937687536766830756131601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (465746924866193370442401261419684233997146555530280062431475881830444721668656800415517375438150937687536766830756131601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (465746924866193370442401261419684233997146555530280062431475881830444721668656800415517375438150937687536766830756131601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24120250116924063162912741764481034419913511928522139839465053206568735930077609951048981197502893772412165976849 : Int) * 465746924866193370442401261419684233997146555530280062431475881830444721668656800415517375438150937687536766830756131601 = (24120250116924063162912741764481034419913511928522139839465053206568735930077609951048981197502893772412165976849 : Int) * 465746924866193370442401261419684233997146555530280062431475881830444721668656800415517375438150937687536766830756131601 := rfl
  have hBridge19 : (q11EdgeS000G039082P04LogP4 * (q11EdgeS000G039082P04LogY ^ 2)) = q11EdgeS000G039082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P04LogY ^ 2) 4 q11EdgeS000G039082P04LogP4 q11EdgeS000G039082P04LogP5 q11EdgeS000G039082P04LogP4_exact hBridge19
theorem q11EdgeS000G039082P04LogP6_exact : (q11EdgeS000G039082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G039082P04LogP6 := by
  have hBridge1 : q11EdgeS000G039082P04LogP6 = N3.frac (722533800352537085805770179845228901012842050671417084317347061242042659361687907926404554617534107266955322621493964994118354030080481) (399742197272483846889789548338520436878392004579206769282918102154437004011561255834131697405108842093106061498915195198522928933872948448113121) := rfl
  have hBridge2 : q11EdgeS000G039082P04LogP5 = N3.frac (24120250116924063162912741764481034419913511928522139839465053206568735930077609951048981197502893772412165976849) (465746924866193370442401261419684233997146555530280062431475881830444721668656800415517375438150937687536766830756131601) := rfl
  have hBridge3 : q11EdgeS000G039082P04LogY = N3.frac (-173076530487) (926435097289) := rfl
  have hInt4 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173076530487 : Int) * (-173076530487 : Int) * (858281989488878895149521 : Int) = (29955485405417440457169 : Int) * 926435097289 * 926435097289 := rfl
  have hBridge8 : (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) = N3.frac (29955485405417440457169) (858281989488878895149521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P04LogY ^ 2) = (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) := pow_two q11EdgeS000G039082P04LogY
  have hBridge10 : (q11EdgeS000G039082P04LogY ^ 2) = N3.frac (29955485405417440457169) (858281989488878895149521) := hBridge9.trans hBridge8
  have hInt11 : (465746924866193370442401261419684233997146555530280062431475881830444721668656800415517375438150937687536766830756131601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (399742197272483846889789548338520436878392004579206769282918102154437004011561255834131697405108842093106061498915195198522928933872948448113121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24120250116924063162912741764481034419913511928522139839465053206568735930077609951048981197502893772412165976849 : Int) * (29955485405417440457169 : Int) * (399742197272483846889789548338520436878392004579206769282918102154437004011561255834131697405108842093106061498915195198522928933872948448113121 : Int) = (722533800352537085805770179845228901012842050671417084317347061242042659361687907926404554617534107266955322621493964994118354030080481 : Int) * 465746924866193370442401261419684233997146555530280062431475881830444721668656800415517375438150937687536766830756131601 * 858281989488878895149521 := rfl
  have hBridge15 : (q11EdgeS000G039082P04LogP5 * (q11EdgeS000G039082P04LogY ^ 2)) = N3.frac (722533800352537085805770179845228901012842050671417084317347061242042659361687907926404554617534107266955322621493964994118354030080481) (399742197272483846889789548338520436878392004579206769282918102154437004011561255834131697405108842093106061498915195198522928933872948448113121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (399742197272483846889789548338520436878392004579206769282918102154437004011561255834131697405108842093106061498915195198522928933872948448113121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (399742197272483846889789548338520436878392004579206769282918102154437004011561255834131697405108842093106061498915195198522928933872948448113121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (722533800352537085805770179845228901012842050671417084317347061242042659361687907926404554617534107266955322621493964994118354030080481 : Int) * 399742197272483846889789548338520436878392004579206769282918102154437004011561255834131697405108842093106061498915195198522928933872948448113121 = (722533800352537085805770179845228901012842050671417084317347061242042659361687907926404554617534107266955322621493964994118354030080481 : Int) * 399742197272483846889789548338520436878392004579206769282918102154437004011561255834131697405108842093106061498915195198522928933872948448113121 := rfl
  have hBridge19 : (q11EdgeS000G039082P04LogP5 * (q11EdgeS000G039082P04LogY ^ 2)) = q11EdgeS000G039082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P04LogY ^ 2) 5 q11EdgeS000G039082P04LogP5 q11EdgeS000G039082P04LogP6 q11EdgeS000G039082P04LogP5_exact hBridge19
def q11EdgeS000G039082P04LogPositive : QI := ⟨((277135829337 : Rat) / 274877906944), ((1108543318889 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G039082P04LogPositive_exact : logPos q11EdgeS000G039082P04LogArgument q11EdgeS000G039082P04LogK = q11EdgeS000G039082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G039082P04LogArgument q11EdgeS000G039082P04LogK q11EdgeS000G039082P04LogDown q11EdgeS000G039082P04LogUp q11EdgeS000G039082P04LogY q11EdgeS000G039082P04LogH0 q11EdgeS000G039082P04LogP6 q11EdgeS000G039082P04LogPositive
    q11EdgeS000G039082P04LogDown_exact q11EdgeS000G039082P04LogUp_exact q11EdgeS000G039082P04LogY_exact q11EdgeS000G039082P04LogH0_exact q11EdgeS000G039082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P04LogDown = N3.frac (376679283401) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G039082P04LogUp = N3.frac (753358566803) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G039082P04LogY = N3.frac (-173076530487) (926435097289) := rfl
  have hBridge7 : q11EdgeS000G039082P04LogH0 = N3.frac (25920496294649218319468694097204317735360164725021792830811935043055378813340418703749549109124018592729467739874466136276) (25616080867640635374332069378082632869843060554165403433731173500674459691776124022853455649098301572814522175691587238055) := rfl
  have hBridge8 : q11EdgeS000G039082P04LogP6 = N3.frac (722533800352537085805770179845228901012842050671417084317347061242042659361687907926404554617534107266955322621493964994118354030080481) (399742197272483846889789548338520436878392004579206769282918102154437004011561255834131697405108842093106061498915195198522928933872948448113121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (376679283401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376679283400 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G039082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (926435097289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926435097288 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-173076530487 : Int) * 1 < (0 : Int) * 926435097289 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173076530486 rfl
  have hBridge16 : q11EdgeS000G039082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G039082P04LogY) = N3.frac (173076530487) (926435097289) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-173076530487) (926435097289))
  have hInt18 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25616080867640635374332069378082632869843060554165403433731173500674459691776124022853455649098301572814522175691587238055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23731636370775543564909105627676681707054325078659743784326674386369481771668122412319571243662231662735083569388883573746314728132895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-173076530487 : Int) * (25920496294649218319468694097204317735360164725021792830811935043055378813340418703749549109124018592729467739874466136276 : Int) * (23731636370775543564909105627676681707054325078659743784326674386369481771668122412319571243662231662735083569388883573746314728132895 : Int) = (-4486229567179025969440242339556860039992098347955576298621419908442837928816446860088853857597806893828496559823666023788022210646412 : Int) * 926435097289 * 25616080867640635374332069378082632869843060554165403433731173500674459691776124022853455649098301572814522175691587238055 := rfl
  have hBridge22 : (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogH0) = N3.frac (-4486229567179025969440242339556860039992098347955576298621419908442837928816446860088853857597806893828496559823666023788022210646412) (23731636370775543564909105627676681707054325078659743784326674386369481771668122412319571243662231662735083569388883573746314728132895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23731636370775543564909105627676681707054325078659743784326674386369481771668122412319571243662231662735083569388883573746314728132895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23731636370775543564909105627676681707054325078659743784326674386369481771668122412319571243662231662735083569388883573746314728132895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4486229567179025969440242339556860039992098347955576298621419908442837928816446860088853857597806893828496559823666023788022210646412 : Int) * (23731636370775543564909105627676681707054325078659743784326674386369481771668122412319571243662231662735083569388883573746314728132895 : Int) = (-8972459134358051938880484679113720079984196695911152597242839816885675857632893720177707715195613787656993119647332047576044421292824 : Int) * 1 * 23731636370775543564909105627676681707054325078659743784326674386369481771668122412319571243662231662735083569388883573746314728132895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogH0)) = N3.frac (-8972459134358051938880484679113720079984196695911152597242839816885675857632893720177707715195613787656993119647332047576044421292824) (23731636370775543564909105627676681707054325078659743784326674386369481771668122412319571243662231662735083569388883573746314728132895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (399742197272483846889789548338520436878392004579206769282918102154437004011561255834131697405108842093106061498915195198522928933872948448113121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (370335201420652203136023160275732549245747880224217156807067608735265086314472435329476817932340718970160852480943116031704015335949818043092960822112428969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173076530487 : Int) * (722533800352537085805770179845228901012842050671417084317347061242042659361687907926404554617534107266955322621493964994118354030080481 : Int) * (370335201420652203136023160275732549245747880224217156807067608735265086314472435329476817932340718970160852480943116031704015335949818043092960822112428969 : Int) = (125053643324603856279260517492498232827642662361547117813343968228018252419167733156003606849557298541151521143365920993791036076973483684860124247 : Int) * 926435097289 * 399742197272483846889789548338520436878392004579206769282918102154437004011561255834131697405108842093106061498915195198522928933872948448113121 := rfl
  have hBridge32 : ((-q11EdgeS000G039082P04LogY) * q11EdgeS000G039082P04LogP6) = N3.frac (125053643324603856279260517492498232827642662361547117813343968228018252419167733156003606849557298541151521143365920993791036076973483684860124247) (370335201420652203136023160275732549245747880224217156807067608735265086314472435329476817932340718970160852480943116031704015335949818043092960822112428969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (926435097289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-173076530487 : Int) * (-173076530487 : Int) * (858281989488878895149521 : Int) = (29955485405417440457169 : Int) * 926435097289 * 926435097289 := rfl
  have hBridge37 : (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) = N3.frac (29955485405417440457169) (858281989488878895149521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G039082P04LogY ^ 2) = (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogY) := pow_two q11EdgeS000G039082P04LogY
  have hBridge39 : (q11EdgeS000G039082P04LogY ^ 2) = N3.frac (29955485405417440457169) (858281989488878895149521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 858281989488878895149521 - (29955485405417440457169 : Int) * 1) * (858281989488878895149521 : Int) = (828326504083461454692352 : Int) * 1 * 858281989488878895149521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G039082P04LogY ^ 2)) = N3.frac (828326504083461454692352) (858281989488878895149521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (370335201420652203136023160275732549245747880224217156807067608735265086314472435329476817932340718970160852480943116031704015335949818043092960822112428969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (858281989488878895149521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (357409879839716921155558407645218143136408887766998409740056851868643194037357790557860325901851187765425032369608662814090504646784497039110447574210838528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (828326504083461454692352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (125053643324603856279260517492498232827642662361547117813343968228018252419167733156003606849557298541151521143365920993791036076973483684860124247 : Int) * 858281989488878895149521 * (357409879839716921155558407645218143136408887766998409740056851868643194037357790557860325901851187765425032369608662814090504646784497039110447574210838528 : Int) = (125053643324603856279260517492498232827642662361547117813343968228018252419167733156003606849557298541151521143365920993791036076973483684860124247 : Int) * 370335201420652203136023160275732549245747880224217156807067608735265086314472435329476817932340718970160852480943116031704015335949818043092960822112428969 * (828326504083461454692352 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G039082P04LogY) * q11EdgeS000G039082P04LogP6) / ((1 : Rat) - (q11EdgeS000G039082P04LogY ^ 2))) = N3.frac (125053643324603856279260517492498232827642662361547117813343968228018252419167733156003606849557298541151521143365920993791036076973483684860124247) (357409879839716921155558407645218143136408887766998409740056851868643194037357790557860325901851187765425032369608662814090504646784497039110447574210838528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (357409879839716921155558407645218143136408887766998409740056851868643194037357790557860325901851187765425032369608662814090504646784497039110447574210838528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (178704939919858460577779203822609071568204443883499204870028425934321597018678895278930162950925593882712516184804331407045252323392248519555223787105419264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (125053643324603856279260517492498232827642662361547117813343968228018252419167733156003606849557298541151521143365920993791036076973483684860124247 : Int) * (178704939919858460577779203822609071568204443883499204870028425934321597018678895278930162950925593882712516184804331407045252323392248519555223787105419264 : Int) = (125053643324603856279260517492498232827642662361547117813343968228018252419167733156003606849557298541151521143365920993791036076973483684860124247 : Int) * 1 * 357409879839716921155558407645218143136408887766998409740056851868643194037357790557860325901851187765425032369608662814090504646784497039110447574210838528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G039082P04LogY) * q11EdgeS000G039082P04LogP6) / ((1 : Rat) - (q11EdgeS000G039082P04LogY ^ 2)))) = N3.frac (125053643324603856279260517492498232827642662361547117813343968228018252419167733156003606849557298541151521143365920993791036076973483684860124247) (178704939919858460577779203822609071568204443883499204870028425934321597018678895278930162950925593882712516184804331407045252323392248519555223787105419264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G039082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G039082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G039082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G039082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((753358566803 : Int) * 549755813888 - (376679283401 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G039082P04LogUp - q11EdgeS000G039082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753358566802 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (376679283401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (753358566802 : Int) = (1 : Int) * 1099511627776 * (376679283401 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G039082P04LogUp - q11EdgeS000G039082P04LogDown) / q11EdgeS000G039082P04LogDown) = N3.frac (1) (753358566802) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (23731636370775543564909105627676681707054325078659743784326674386369481771668122412319571243662231662735083569388883573746314728132895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (178704939919858460577779203822609071568204443883499204870028425934321597018678895278930162950925593882712516184804331407045252323392248519555223787105419264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (9828771695592215331777856210243498936251244413592456267851563426387687836027339240341158962300907663549188390164238227387488877786573668575537308290798059520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8972459134358051938880484679113720079984196695911152597242839816885675857632893720177707715195613787656993119647332047576044421292824 : Int) * 178704939919858460577779203822609071568204443883499204870028425934321597018678895278930162950925593882712516184804331407045252323392248519555223787105419264 - (125053643324603856279260517492498232827642662361547117813343968228018252419167733156003606849557298541151521143365920993791036076973483684860124247 : Int) * 23731636370775543564909105627676681707054325078659743784326674386369481771668122412319571243662231662735083569388883573746314728132895) * (9828771695592215331777856210243498936251244413592456267851563426387687836027339240341158962300907663549188390164238227387488877786573668575537308290798059520 : Int) = (-3716062860775213352005461068406018427997025736595674331667411852704995340562455614248987648559778527782569207323804544905867329620382756723718181655819474609 : Int) * 23731636370775543564909105627676681707054325078659743784326674386369481771668122412319571243662231662735083569388883573746314728132895 * 178704939919858460577779203822609071568204443883499204870028425934321597018678895278930162950925593882712516184804331407045252323392248519555223787105419264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P04LogY) * q11EdgeS000G039082P04LogP6) / ((1 : Rat) - (q11EdgeS000G039082P04LogY ^ 2))))) = N3.frac (-3716062860775213352005461068406018427997025736595674331667411852704995340562455614248987648559778527782569207323804544905867329620382756723718181655819474609) (9828771695592215331777856210243498936251244413592456267851563426387687836027339240341158962300907663549188390164238227387488877786573668575537308290798059520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G039082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9828771695592215331777856210243498936251244413592456267851563426387687836027339240341158962300907663549188390164238227387488877786573668575537308290798059520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (937344712790700467279229756378507512688755456313367487702518789900559218981489109071842094640818373064917410866187880266903770235688559396318178967552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3716062860775213352005461068406018427997025736595674331667411852704995340562455614248987648559778527782569207323804544905867329620382756723718181655819474609 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 9828771695592215331777856210243498936251244413592456267851563426387687836027339240341158962300907663549188390164238227387488877786573668575537308290798059520) * (937344712790700467279229756378507512688755456313367487702518789900559218981489109071842094640818373064917410866187880266903770235688559396318178967552000000000000000000000 : Int) = (945044318920045932664735724140472830839303586053169436783075440726938334006744262345287013888314662613713932074580386588791181906037114162517223803985901895366362085683743 : Int) * 9828771695592215331777856210243498936251244413592456267851563426387687836027339240341158962300907663549188390164238227387488877786573668575537308290798059520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P04LogY) * q11EdgeS000G039082P04LogP6) / ((1 : Rat) - (q11EdgeS000G039082P04LogY ^ 2))))) + ((q11EdgeS000G039082P04LogK : Rat) * L2.lo)) = N3.frac (945044318920045932664735724140472830839303586053169436783075440726938334006744262345287013888314662613713932074580386588791181906037114162517223803985901895366362085683743) (937344712790700467279229756378507512688755456313367487702518789900559218981489109071842094640818373064917410866187880266903770235688559396318178967552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (23731636370775543564909105627676681707054325078659743784326674386369481771668122412319571243662231662735083569388883573746314728132895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (178704939919858460577779203822609071568204443883499204870028425934321597018678895278930162950925593882712516184804331407045252323392248519555223787105419264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (9828771695592215331777856210243498936251244413592456267851563426387687836027339240341158962300907663549188390164238227387488877786573668575537308290798059520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8972459134358051938880484679113720079984196695911152597242839816885675857632893720177707715195613787656993119647332047576044421292824 : Int) * 178704939919858460577779203822609071568204443883499204870028425934321597018678895278930162950925593882712516184804331407045252323392248519555223787105419264 + (125053643324603856279260517492498232827642662361547117813343968228018252419167733156003606849557298541151521143365920993791036076973483684860124247 : Int) * 23731636370775543564909105627676681707054325078659743784326674386369481771668122412319571243662231662735083569388883573746314728132895) * (9828771695592215331777856210243498936251244413592456267851563426387687836027339240341158962300907663549188390164238227387488877786573668575537308290798059520 : Int) = (-3716062847019312586299036877687361503822220125554981471897228893237158835480447848140537001399381774331266367797137219135616020303368788256634976321205807439 : Int) * 23731636370775543564909105627676681707054325078659743784326674386369481771668122412319571243662231662735083569388883573746314728132895 * 178704939919858460577779203822609071568204443883499204870028425934321597018678895278930162950925593882712516184804331407045252323392248519555223787105419264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P04LogY) * q11EdgeS000G039082P04LogP6) / ((1 : Rat) - (q11EdgeS000G039082P04LogY ^ 2))))) = N3.frac (-3716062847019312586299036877687361503822220125554981471897228893237158835480447848140537001399381774331266367797137219135616020303368788256634976321205807439) (9828771695592215331777856210243498936251244413592456267851563426387687836027339240341158962300907663549188390164238227387488877786573668575537308290798059520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (9828771695592215331777856210243498936251244413592456267851563426387687836027339240341158962300907663549188390164238227387488877786573668575537308290798059520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753358566802 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9828771695592215331777856210243498936251244413592456267851563426387687836027339240341158962300907663549188390164238227387488877786573668575537308290798059520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3716062847019312586299036877687361503822220125554981471897228893237158835480447848140537001399381774331266367797137219135616020303368788256634976321205807439 : Int) * 753358566802 + (1 : Int) * 9828771695592215331777856210243498936251244413592456267851563426387687836027339240341158962300907663549188390164238227387488877786573668575537308290798059520) * (9828771695592215331777856210243498936251244413592456267851563426387687836027339240341158962300907663549188390164238227387488877786573668575537308290798059520 : Int) = (-3716062847006265981231127106197069297501134570304600700222579776172784775465100930715668812583172214524255637267623889747794938491504208934029675179855161679 : Int) * 9828771695592215331777856210243498936251244413592456267851563426387687836027339240341158962300907663549188390164238227387488877786573668575537308290798059520 * 753358566802 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P04LogY) * q11EdgeS000G039082P04LogP6) / ((1 : Rat) - (q11EdgeS000G039082P04LogY ^ 2))))) + ((q11EdgeS000G039082P04LogUp - q11EdgeS000G039082P04LogDown) / q11EdgeS000G039082P04LogDown)) = N3.frac (-3716062847006265981231127106197069297501134570304600700222579776172784775465100930715668812583172214524255637267623889747794938491504208934029675179855161679) (9828771695592215331777856210243498936251244413592456267851563426387687836027339240341158962300907663549188390164238227387488877786573668575537308290798059520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G039082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9828771695592215331777856210243498936251244413592456267851563426387687836027339240341158962300907663549188390164238227387488877786573668575537308290798059520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (937344712790700467279229756378507512688755456313367487702518789900559218981489109071842094640818373064917410866187880266903770235688559396318178967552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3716062847006265981231127106197069297501134570304600700222579776172784775465100930715668812583172214524255637267623889747794938491504208934029675179855161679 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 9828771695592215331777856210243498936251244413592456267851563426387687836027339240341158962300907663549188390164238227387488877786573668575537308290798059520) * (937344712790700467279229756378507512688755456313367487702518789900559218981489109071842094640818373064917410866187880266903770235688559396318178967552000000000000000000000 : Int) = (945044320233155079812295033680280490099046978874630220676406450149182928354989674254971596755809340323197640263665628906484011792397952503702172175066058247137819244400097 : Int) * 9828771695592215331777856210243498936251244413592456267851563426387687836027339240341158962300907663549188390164238227387488877786573668575537308290798059520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P04LogY) * q11EdgeS000G039082P04LogP6) / ((1 : Rat) - (q11EdgeS000G039082P04LogY ^ 2))))) + ((q11EdgeS000G039082P04LogUp - q11EdgeS000G039082P04LogDown) / q11EdgeS000G039082P04LogDown)) + ((q11EdgeS000G039082P04LogK : Rat) * L2.hi)) = N3.frac (945044320233155079812295033680280490099046978874630220676406450149182928354989674254971596755809340323197640263665628906484011792397952503702172175066058247137819244400097) (937344712790700467279229756378507512688755456313367487702518789900559218981489109071842094640818373064917410866187880266903770235688559396318178967552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (937344712790700467279229756378507512688755456313367487702518789900559218981489109071842094640818373064917410866187880266903770235688559396318178967552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1108543317348 : Int) * 937344712790700467279229756378507512688755456313367487702518789900559218981489109071842094640818373064917410866187880266903770235688559396318178967552000000000000000000000 ≤ (945044318920045932664735724140472830839303586053169436783075440726938334006744262345287013888314662613713932074580386588791181906037114162517223803985901895366362085683743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 629595018560583368444799873292201620398533666533632509416016706465053277982071151893401948761059356884362572699419263903206220133165380348578019237616408705542651870445568 rfl
  have hInt115 : (945044318920045932664735724140472830839303586053169436783075440726938334006744262345287013888314662613713932074580386588791181906037114162517223803985901895366362085683743 : Int) * 1099511627776 < ((1108543317348 : Int)+1) * 937344712790700467279229756378507512688755456313367487702518789900559218981489109071842094640818373064917410866187880266903770235688559396318178967552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307749694230117098834429883086305892290221789779734978286502083435505940999417957178440145879759016180554838166768616363697550102523179047740159729935591294457348129554431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P04LogY) * q11EdgeS000G039082P04LogP6) / ((1 : Rat) - (q11EdgeS000G039082P04LogY ^ 2))))) + ((q11EdgeS000G039082P04LogK : Rat) * L2.lo))) = N3.frac (1108543317348) 1099511627776 := root129_rdn_cert (1108543317348 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (937344712790700467279229756378507512688755456313367487702518789900559218981489109071842094640818373064917410866187880266903770235688559396318178967552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1108543318889 : Int)-1) * 937344712790700467279229756378507512688755456313367487702518789900559218981489109071842094640818373064917410866187880266903770235688559396318178967552000000000000000000000 < (945044320233155079812295033680280490099046978874630220676406450149182928354989674254971596755809340323197640263665628906484011792397952503702172175066058247137819244400097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 897513148649907456047539953023449108900470788653042368166427495059978704829755588627211009271700060445245815915925965987866522589038154175444802916356930421209025082294271 rfl
  have hInt119 : (945044320233155079812295033680280490099046978874630220676406450149182928354989674254971596755809340323197640263665628906484011792397952503702172175066058247137819244400097 : Int) * 1099511627776 ≤ (1108543318889 : Int) * 937344712790700467279229756378507512688755456313367487702518789900559218981489109071842094640818373064917410866187880266903770235688559396318178967552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39831564140793011231689803355058403788284667660325119536091294840580514151733520444631085369118312619671594950261914279037247646650405220873376051195069578790974917705728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P04LogY) * q11EdgeS000G039082P04LogP6) / ((1 : Rat) - (q11EdgeS000G039082P04LogY ^ 2))))) + ((q11EdgeS000G039082P04LogUp - q11EdgeS000G039082P04LogDown) / q11EdgeS000G039082P04LogDown)) + ((q11EdgeS000G039082P04LogK : Rat) * L2.hi))) = N3.frac (1108543318889) 1099511627776 := root129_rup_cert (1108543318889 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G039082P04LogPositive.lo = N3.frac (277135829337) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G039082P04LogPositive.hi = N3.frac (1108543318889) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1108543317348 : Int) * 274877906944 = (277135829337 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P04LogY) * q11EdgeS000G039082P04LogP6) / ((1 : Rat) - (q11EdgeS000G039082P04LogY ^ 2))))) + ((q11EdgeS000G039082P04LogK : Rat) * L2.lo))) = q11EdgeS000G039082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1108543318889 : Int) * 1099511627776 = (1108543318889 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G039082P04LogY * q11EdgeS000G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P04LogY) * q11EdgeS000G039082P04LogP6) / ((1 : Rat) - (q11EdgeS000G039082P04LogY ^ 2))))) + ((q11EdgeS000G039082P04LogUp - q11EdgeS000G039082P04LogDown) / q11EdgeS000G039082P04LogDown)) + ((q11EdgeS000G039082P04LogK : Rat) * L2.hi))) = q11EdgeS000G039082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G039082P04LogValue : QI := ⟨((277135829337 : Rat) / 274877906944), ((1108543318889 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G039082P04LogValue_exact : logI q11EdgeS000G039082P04LogArgument = q11EdgeS000G039082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G039082P04LogArgument q11EdgeS000G039082P04LogK q11EdgeS000G039082P04LogPositive q11EdgeS000G039082P04LogValue q11EdgeS000G039082P04LogK_exact q11EdgeS000G039082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P04LogArgument = N3.frac (68643475665220491339653405832037938884692601) (25045941929481746637651382504050840025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25045941929481746637651382504050840025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25045941929481746637651382504050840024999999 rfl
  have hInt7 : (0 : Int) * 25045941929481746637651382504050840025000000 < (68643475665220491339653405832037938884692601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68643475665220491339653405832037938884692600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G039082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082P04LogPositive.lo = N3.frac (277135829337) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G039082P04LogPositive.hi = N3.frac (1108543318889) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G039082P04LogValue.lo = N3.frac (277135829337) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G039082P04LogValue.hi = N3.frac (1108543318889) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (277135829337 : Int) * 274877906944 = (277135829337 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G039082P04LogPositive.lo = q11EdgeS000G039082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1108543318889 : Int) * 1099511627776 = (1108543318889 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G039082P04LogPositive.hi = q11EdgeS000G039082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G039082P04AtanMagnitude : Rat := ((8277866205781175095051 : Rat) / 346996749850000000000)
def q11EdgeS000G039082P04AtanReduced : Rat := ((346996749850000000000 : Rat) / 8277866205781175095051)
def q11EdgeS000G039082P04AtanRatio : Rat := ((346996749850000000000 : Rat) / 8277866205781175095051)
def q11EdgeS000G039082P04AtanDown : Rat := ((46090013027 : Rat) / 1099511627776)
def q11EdgeS000G039082P04AtanUp : Rat := ((11522503257 : Rat) / 274877906944)
def q11EdgeS000G039082P04AtanIndex : Nat := 0
theorem q11EdgeS000G039082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G039082P04AtanArgument = q11EdgeS000G039082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G039082P04AtanArgument = N3.frac (8277866205781175095051) (346996749850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (0 : Int) * 346996749850000000000 ≤ (8277866205781175095051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8277866205781175095051 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G039082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G039082P04AtanMagnitude = N3.frac (8277866205781175095051) (346996749850000000000) := rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8277866205781175095051 : Int) * 346996749850000000000 = (8277866205781175095051 : Int) * 346996749850000000000 := rfl
  have hBridge11 : q11EdgeS000G039082P04AtanArgument = q11EdgeS000G039082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G039082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G039082P04AtanMagnitude = q11EdgeS000G039082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G039082P04AtanMagnitude = N3.frac (8277866205781175095051) (346996749850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (1 : Int) * 346996749850000000000 < (8277866205781175095051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7930869455931175095050 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G039082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8277866205781175095051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8277866205781175095051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 346996749850000000000 * (8277866205781175095051 : Int) = (346996749850000000000 : Int) * 1 * (8277866205781175095051 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G039082P04AtanMagnitude) = N3.frac (346996749850000000000) (8277866205781175095051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G039082P04AtanReduced = N3.frac (346996749850000000000) (8277866205781175095051) := rfl
  have hInt14 : (8277866205781175095051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8277866205781175095051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (346996749850000000000 : Int) * 8277866205781175095051 = (346996749850000000000 : Int) * 8277866205781175095051 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G039082P04AtanMagnitude) = q11EdgeS000G039082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G039082P04AtanIndex_exact : atIdx q11EdgeS000G039082P04AtanReduced = q11EdgeS000G039082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G039082P04AtanReduced = N3.frac (346996749850000000000) (8277866205781175095051) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8277866205781175095051 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8277866205781175095050 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (346996749850000000000 : Int) * 8 < (1 : Int) * 8277866205781175095051 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501892206981175095050 rfl
  have hBridge13 : q11EdgeS000G039082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G039082P04AtanIndex]
theorem q11EdgeS000G039082P04AtanRatio_exact : (q11EdgeS000G039082P04AtanReduced - (q11EdgeS000G039082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G039082P04AtanReduced * ((q11EdgeS000G039082P04AtanIndex : Rat) / 4)) = q11EdgeS000G039082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G039082P04AtanReduced = N3.frac (346996749850000000000) (8277866205781175095051) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G039082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G039082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G039082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G039082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8277866205781175095051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8277866205781175095051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((346996749850000000000 : Int) * 1 - (0 : Int) * 8277866205781175095051) * (8277866205781175095051 : Int) = (346996749850000000000 : Int) * 8277866205781175095051 * 1 := rfl
  have hBridge16 : (q11EdgeS000G039082P04AtanReduced - ((q11EdgeS000G039082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (346996749850000000000) (8277866205781175095051) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8277866205781175095051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (346996749850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8277866205781175095051 * 1 := rfl
  have hBridge22 : (q11EdgeS000G039082P04AtanReduced * ((q11EdgeS000G039082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G039082P04AtanReduced * ((q11EdgeS000G039082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8277866205781175095051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8277866205781175095051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (346996749850000000000 : Int) * 1 * (8277866205781175095051 : Int) = (346996749850000000000 : Int) * 8277866205781175095051 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082P04AtanReduced - ((q11EdgeS000G039082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082P04AtanReduced * ((q11EdgeS000G039082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (346996749850000000000) (8277866205781175095051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G039082P04AtanRatio = N3.frac (346996749850000000000) (8277866205781175095051) := rfl
  have hInt35 : (8277866205781175095051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8277866205781175095051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (346996749850000000000 : Int) * 8277866205781175095051 = (346996749850000000000 : Int) * 8277866205781175095051 := rfl
  have hBridge38 : ((q11EdgeS000G039082P04AtanReduced - ((q11EdgeS000G039082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082P04AtanReduced * ((q11EdgeS000G039082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G039082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G039082P04AtanDown_exact : rdn q11EdgeS000G039082P04AtanRatio = q11EdgeS000G039082P04AtanDown := by
  have hBridge1 : q11EdgeS000G039082P04AtanRatio = N3.frac (346996749850000000000) (8277866205781175095051) := rfl
  have hInt2 : 0 < (8277866205781175095051 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (46090013027 : Int) * 8277866205781175095051 ≤ (346996749850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 337560991331446770623 rfl
  have hInt4 : (346996749850000000000 : Int) * 1099511627776 < ((46090013027 : Int)+1) * 8277866205781175095051 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7940305214449728324427 rfl
  have hBridge5 : (rdn q11EdgeS000G039082P04AtanRatio) = N3.frac (46090013027) 1099511627776 := root129_rdn_cert (46090013027 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082P04AtanDown = N3.frac (46090013027) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46090013027 : Int) * 1099511627776 = (46090013027 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G039082P04AtanRatio) = q11EdgeS000G039082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G039082P04AtanUp_exact : rup q11EdgeS000G039082P04AtanRatio = q11EdgeS000G039082P04AtanUp := by
  have hBridge1 : q11EdgeS000G039082P04AtanRatio = N3.frac (346996749850000000000) (8277866205781175095051) := rfl
  have hInt2 : 0 < (8277866205781175095051 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((46090013028 : Int)-1) * 8277866205781175095051 < (346996749850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337560991331446770622 rfl
  have hInt4 : (346996749850000000000 : Int) * 1099511627776 ≤ (46090013028 : Int) * 8277866205781175095051 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7940305214449728324428 rfl
  have hBridge5 : (rup q11EdgeS000G039082P04AtanRatio) = N3.frac (46090013028) 1099511627776 := root129_rup_cert (46090013028 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082P04AtanUp = N3.frac (11522503257) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46090013028 : Int) * 274877906944 = (11522503257 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G039082P04AtanRatio) = q11EdgeS000G039082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G039082P04AtanH0 : Rat := ((8942260586151888838764915929432167904408405208830552348030773532124534085673353266276699648178989462295475546782158188619853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G039082P04AtanH1 : Rat := ((2464467253686354225921605068080255824089613891171904131045854088523673842411569148782176030733106203 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G039082P04AtanH2 : Rat := ((1222890310318423603701974709408894202526134472362575784994418152768215028413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G039082P04AtanH3 : Rat := ((144491202059700550937003872747277852142255827461999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G039082P04AtanH4 : Rat := ((13279065412053459654443375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G039082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082P04AtanP1 : Rat := ((2124289300829029702729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G039082P04AtanP2 : Rat := ((4512605033616687854466081247406934110047441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G039082P04AtanP3 : Rat := ((9586078591779153920234885390518803027330133496027220184317166489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G039082P04AtanP4 : Rat := ((20363604189422668521087523439516876732922198502014622181044316430797956822227270648481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G039082P04AtanP5 : Rat := ((43258186505907780644441144296235994038019079939578717294345415554120709408718833651363901238687230485404649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G039082P04AtanP6 : Rat := ((91892902767766606709321793898199334312072844762460489822441948045698504954827409566165033830333846436089491604479022533744587121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G039082P04AtanH6_exact : hsum (-q11EdgeS000G039082P04AtanDown ^ 2) 6 0 = q11EdgeS000G039082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G039082P04AtanDown = N3.frac (46090013027) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46090013027 : Int) * (46090013027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2124289300829029702729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P04AtanDown ^ 2) = (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) := pow_two q11EdgeS000G039082P04AtanDown
  have hBridge8 : (q11EdgeS000G039082P04AtanDown ^ 2) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P04AtanDown ^ 2)) = N3.frac (-2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G039082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G039082P04AtanH5_exact : hsum (-q11EdgeS000G039082P04AtanDown ^ 2) 5 1 = q11EdgeS000G039082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G039082P04AtanDown = N3.frac (46090013027) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46090013027 : Int) * (46090013027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2124289300829029702729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P04AtanDown ^ 2) = (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) := pow_two q11EdgeS000G039082P04AtanDown
  have hBridge8 : (q11EdgeS000G039082P04AtanDown ^ 2) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P04AtanDown ^ 2)) = N3.frac (-2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2124289300829029702729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P04AtanDown ^ 2)) * q11EdgeS000G039082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082P04AtanDown ^ 2)) * q11EdgeS000G039082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082P04AtanDown ^ 2)) * q11EdgeS000G039082P04AtanH6)) = q11EdgeS000G039082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P04AtanDown ^ 2) 5 0 q11EdgeS000G039082P04AtanH6 q11EdgeS000G039082P04AtanH5 q11EdgeS000G039082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_df3e8cce3b1870ee : q11EdgeS000G039082P04AtanH4 = N3.frac (13279065412053459654443375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G039082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P04AtanH4_exact : hsum (-q11EdgeS000G039082P04AtanDown ^ 2) 4 2 = q11EdgeS000G039082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G039082P04AtanDown = N3.frac (46090013027) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46090013027 : Int) * (46090013027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2124289300829029702729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P04AtanDown ^ 2) = (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) := pow_two q11EdgeS000G039082P04AtanDown
  have hBridge8 : (q11EdgeS000G039082P04AtanDown ^ 2) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P04AtanDown ^ 2)) = N3.frac (-2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P04AtanH4 = N3.frac (13279065412053459654443375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df3e8cce3b1870ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2124289300829029702729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2124289300829029702729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P04AtanDown ^ 2)) * q11EdgeS000G039082P04AtanH5) = N3.frac (-2124289300829029702729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2124289300829029702729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13279065412053459654443375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082P04AtanDown ^ 2)) * q11EdgeS000G039082P04AtanH5)) = N3.frac (13279065412053459654443375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13279065412053459654443375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13279065412053459654443375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082P04AtanDown ^ 2)) * q11EdgeS000G039082P04AtanH5)) = q11EdgeS000G039082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P04AtanDown ^ 2) 4 1 q11EdgeS000G039082P04AtanH5 q11EdgeS000G039082P04AtanH4 q11EdgeS000G039082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ebd1b967fd45f00a : q11EdgeS000G039082P04AtanH3 = N3.frac (144491202059700550937003872747277852142255827461999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G039082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P04AtanH3_exact : hsum (-q11EdgeS000G039082P04AtanDown ^ 2) 3 3 = q11EdgeS000G039082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G039082P04AtanDown = N3.frac (46090013027) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46090013027 : Int) * (46090013027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2124289300829029702729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P04AtanDown ^ 2) = (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) := pow_two q11EdgeS000G039082P04AtanDown
  have hBridge8 : (q11EdgeS000G039082P04AtanDown ^ 2) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P04AtanDown ^ 2)) = N3.frac (-2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P04AtanH3 = N3.frac (144491202059700550937003872747277852142255827461999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ebd1b967fd45f00a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P04AtanH4 = N3.frac (13279065412053459654443375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df3e8cce3b1870ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2124289300829029702729 : Int) * (13279065412053459654443375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-28208576579833995022989384519166686240213470375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P04AtanDown ^ 2)) * q11EdgeS000G039082P04AtanH4) = N3.frac (-28208576579833995022989384519166686240213470375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-28208576579833995022989384519166686240213470375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144491202059700550937003872747277852142255827461999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082P04AtanDown ^ 2)) * q11EdgeS000G039082P04AtanH4)) = N3.frac (144491202059700550937003872747277852142255827461999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144491202059700550937003872747277852142255827461999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144491202059700550937003872747277852142255827461999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082P04AtanDown ^ 2)) * q11EdgeS000G039082P04AtanH4)) = q11EdgeS000G039082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P04AtanDown ^ 2) 3 2 q11EdgeS000G039082P04AtanH4 q11EdgeS000G039082P04AtanH3 q11EdgeS000G039082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3c7ee655c9d0fcf0 : q11EdgeS000G039082P04AtanH2 = N3.frac (1222890310318423603701974709408894202526134472362575784994418152768215028413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G039082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P04AtanH2_exact : hsum (-q11EdgeS000G039082P04AtanDown ^ 2) 2 4 = q11EdgeS000G039082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G039082P04AtanDown = N3.frac (46090013027) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46090013027 : Int) * (46090013027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2124289300829029702729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P04AtanDown ^ 2) = (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) := pow_two q11EdgeS000G039082P04AtanDown
  have hBridge8 : (q11EdgeS000G039082P04AtanDown ^ 2) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P04AtanDown ^ 2)) = N3.frac (-2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P04AtanH2 = N3.frac (1222890310318423603701974709408894202526134472362575784994418152768215028413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3c7ee655c9d0fcf0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P04AtanH3 = N3.frac (144491202059700550937003872747277852142255827461999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ebd1b967fd45f00a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2124289300829029702729 : Int) * (144491202059700550937003872747277852142255827461999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-306941114599347339850091721189665788462373634445630596770988945514095271 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P04AtanDown ^ 2)) * q11EdgeS000G039082P04AtanH3) = N3.frac (-306941114599347339850091721189665788462373634445630596770988945514095271) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-306941114599347339850091721189665788462373634445630596770988945514095271 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222890310318423603701974709408894202526134472362575784994418152768215028413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082P04AtanDown ^ 2)) * q11EdgeS000G039082P04AtanH3)) = N3.frac (1222890310318423603701974709408894202526134472362575784994418152768215028413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222890310318423603701974709408894202526134472362575784994418152768215028413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222890310318423603701974709408894202526134472362575784994418152768215028413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082P04AtanDown ^ 2)) * q11EdgeS000G039082P04AtanH3)) = q11EdgeS000G039082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P04AtanDown ^ 2) 2 3 q11EdgeS000G039082P04AtanH3 q11EdgeS000G039082P04AtanH2 q11EdgeS000G039082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b860b5d80251becb : q11EdgeS000G039082P04AtanH1 = N3.frac (2464467253686354225921605068080255824089613891171904131045854088523673842411569148782176030733106203) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G039082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P04AtanH1_exact : hsum (-q11EdgeS000G039082P04AtanDown ^ 2) 1 5 = q11EdgeS000G039082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G039082P04AtanDown = N3.frac (46090013027) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46090013027 : Int) * (46090013027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2124289300829029702729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P04AtanDown ^ 2) = (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) := pow_two q11EdgeS000G039082P04AtanDown
  have hBridge8 : (q11EdgeS000G039082P04AtanDown ^ 2) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P04AtanDown ^ 2)) = N3.frac (-2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P04AtanH1 = N3.frac (2464467253686354225921605068080255824089613891171904131045854088523673842411569148782176030733106203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b860b5d80251becb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P04AtanH2 = N3.frac (1222890310318423603701974709408894202526134472362575784994418152768215028413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3c7ee655c9d0fcf0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2124289300829029702729 : Int) * (1222890310318423603701974709408894202526134472362575784994418152768215028413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2597772802296919244645002545576868276509832150029818242978968510989940865070686494345179678639077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P04AtanDown ^ 2)) * q11EdgeS000G039082P04AtanH2) = N3.frac (-2597772802296919244645002545576868276509832150029818242978968510989940865070686494345179678639077) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2597772802296919244645002545576868276509832150029818242978968510989940865070686494345179678639077 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464467253686354225921605068080255824089613891171904131045854088523673842411569148782176030733106203 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082P04AtanDown ^ 2)) * q11EdgeS000G039082P04AtanH2)) = N3.frac (2464467253686354225921605068080255824089613891171904131045854088523673842411569148782176030733106203) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464467253686354225921605068080255824089613891171904131045854088523673842411569148782176030733106203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464467253686354225921605068080255824089613891171904131045854088523673842411569148782176030733106203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082P04AtanDown ^ 2)) * q11EdgeS000G039082P04AtanH2)) = q11EdgeS000G039082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P04AtanDown ^ 2) 1 4 q11EdgeS000G039082P04AtanH2 q11EdgeS000G039082P04AtanH1 q11EdgeS000G039082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7387c59f2da9468a : q11EdgeS000G039082P04AtanH0 = N3.frac (8942260586151888838764915929432167904408405208830552348030773532124534085673353266276699648178989462295475546782158188619853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G039082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P04AtanH0_exact : hsum (-q11EdgeS000G039082P04AtanDown ^ 2) 0 6 = q11EdgeS000G039082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G039082P04AtanDown = N3.frac (46090013027) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46090013027 : Int) * (46090013027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2124289300829029702729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P04AtanDown ^ 2) = (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) := pow_two q11EdgeS000G039082P04AtanDown
  have hBridge8 : (q11EdgeS000G039082P04AtanDown ^ 2) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P04AtanDown ^ 2)) = N3.frac (-2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P04AtanH0 = N3.frac (8942260586151888838764915929432167904408405208830552348030773532124534085673353266276699648178989462295475546782158188619853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7387c59f2da9468a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P04AtanH1 = N3.frac (2464467253686354225921605068080255824089613891171904131045854088523673842411569148782176030733106203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b860b5d80251becb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2124289300829029702729 : Int) * (2464467253686354225921605068080255824089613891171904131045854088523673842411569148782176030733106203 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5235241419249424392844001558268240144025363322707123927461138288809924615001473115021500936688123629928944103411875927987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P04AtanDown ^ 2)) * q11EdgeS000G039082P04AtanH1) = N3.frac (-5235241419249424392844001558268240144025363322707123927461138288809924615001473115021500936688123629928944103411875927987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5235241419249424392844001558268240144025363322707123927461138288809924615001473115021500936688123629928944103411875927987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942260586151888838764915929432167904408405208830552348030773532124534085673353266276699648178989462295475546782158188619853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082P04AtanDown ^ 2)) * q11EdgeS000G039082P04AtanH1)) = N3.frac (8942260586151888838764915929432167904408405208830552348030773532124534085673353266276699648178989462295475546782158188619853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942260586151888838764915929432167904408405208830552348030773532124534085673353266276699648178989462295475546782158188619853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942260586151888838764915929432167904408405208830552348030773532124534085673353266276699648178989462295475546782158188619853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082P04AtanDown ^ 2)) * q11EdgeS000G039082P04AtanH1)) = q11EdgeS000G039082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P04AtanDown ^ 2) 0 5 q11EdgeS000G039082P04AtanH1 q11EdgeS000G039082P04AtanH0 q11EdgeS000G039082P04AtanH1_exact hBridge33
theorem q11EdgeS000G039082P04AtanP0_exact : (q11EdgeS000G039082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G039082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G039082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b45e8110f72623ab : q11EdgeS000G039082P04AtanP1 = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G039082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P04AtanP1_exact : (q11EdgeS000G039082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G039082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G039082P04AtanP1 = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b45e8110f72623ab
  have hBridge2 : q11EdgeS000G039082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082P04AtanDown = N3.frac (46090013027) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46090013027 : Int) * (46090013027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2124289300829029702729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P04AtanDown ^ 2) = (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) := pow_two q11EdgeS000G039082P04AtanDown
  have hBridge10 : (q11EdgeS000G039082P04AtanDown ^ 2) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2124289300829029702729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2124289300829029702729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P04AtanP0 * (q11EdgeS000G039082P04AtanDown ^ 2)) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2124289300829029702729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2124289300829029702729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P04AtanP0 * (q11EdgeS000G039082P04AtanDown ^ 2)) = q11EdgeS000G039082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P04AtanDown ^ 2) 0 q11EdgeS000G039082P04AtanP0 q11EdgeS000G039082P04AtanP1 q11EdgeS000G039082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d58291a1ccf8dd87 : q11EdgeS000G039082P04AtanP2 = N3.frac (4512605033616687854466081247406934110047441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G039082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P04AtanP2_exact : (q11EdgeS000G039082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G039082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G039082P04AtanP2 = N3.frac (4512605033616687854466081247406934110047441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d58291a1ccf8dd87
  have hBridge2 : q11EdgeS000G039082P04AtanP1 = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b45e8110f72623ab
  have hBridge3 : q11EdgeS000G039082P04AtanDown = N3.frac (46090013027) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46090013027 : Int) * (46090013027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2124289300829029702729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P04AtanDown ^ 2) = (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) := pow_two q11EdgeS000G039082P04AtanDown
  have hBridge10 : (q11EdgeS000G039082P04AtanDown ^ 2) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2124289300829029702729 : Int) * (2124289300829029702729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4512605033616687854466081247406934110047441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P04AtanP1 * (q11EdgeS000G039082P04AtanDown ^ 2)) = N3.frac (4512605033616687854466081247406934110047441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4512605033616687854466081247406934110047441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4512605033616687854466081247406934110047441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P04AtanP1 * (q11EdgeS000G039082P04AtanDown ^ 2)) = q11EdgeS000G039082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P04AtanDown ^ 2) 1 q11EdgeS000G039082P04AtanP1 q11EdgeS000G039082P04AtanP2 q11EdgeS000G039082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c7bdee2dfef2c814 : q11EdgeS000G039082P04AtanP3 = N3.frac (9586078591779153920234885390518803027330133496027220184317166489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G039082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P04AtanP3_exact : (q11EdgeS000G039082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G039082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G039082P04AtanP3 = N3.frac (9586078591779153920234885390518803027330133496027220184317166489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c7bdee2dfef2c814
  have hBridge2 : q11EdgeS000G039082P04AtanP2 = N3.frac (4512605033616687854466081247406934110047441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d58291a1ccf8dd87
  have hBridge3 : q11EdgeS000G039082P04AtanDown = N3.frac (46090013027) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46090013027 : Int) * (46090013027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2124289300829029702729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P04AtanDown ^ 2) = (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) := pow_two q11EdgeS000G039082P04AtanDown
  have hBridge10 : (q11EdgeS000G039082P04AtanDown ^ 2) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4512605033616687854466081247406934110047441 : Int) * (2124289300829029702729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (9586078591779153920234885390518803027330133496027220184317166489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P04AtanP2 * (q11EdgeS000G039082P04AtanDown ^ 2)) = N3.frac (9586078591779153920234885390518803027330133496027220184317166489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9586078591779153920234885390518803027330133496027220184317166489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (9586078591779153920234885390518803027330133496027220184317166489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P04AtanP2 * (q11EdgeS000G039082P04AtanDown ^ 2)) = q11EdgeS000G039082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P04AtanDown ^ 2) 2 q11EdgeS000G039082P04AtanP2 q11EdgeS000G039082P04AtanP3 q11EdgeS000G039082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c843065f1437b749 : q11EdgeS000G039082P04AtanP4 = N3.frac (20363604189422668521087523439516876732922198502014622181044316430797956822227270648481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G039082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P04AtanP4_exact : (q11EdgeS000G039082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G039082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G039082P04AtanP4 = N3.frac (20363604189422668521087523439516876732922198502014622181044316430797956822227270648481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c843065f1437b749
  have hBridge2 : q11EdgeS000G039082P04AtanP3 = N3.frac (9586078591779153920234885390518803027330133496027220184317166489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c7bdee2dfef2c814
  have hBridge3 : q11EdgeS000G039082P04AtanDown = N3.frac (46090013027) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46090013027 : Int) * (46090013027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2124289300829029702729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P04AtanDown ^ 2) = (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) := pow_two q11EdgeS000G039082P04AtanDown
  have hBridge10 : (q11EdgeS000G039082P04AtanDown ^ 2) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9586078591779153920234885390518803027330133496027220184317166489 : Int) * (2124289300829029702729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20363604189422668521087523439516876732922198502014622181044316430797956822227270648481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P04AtanP3 * (q11EdgeS000G039082P04AtanDown ^ 2)) = N3.frac (20363604189422668521087523439516876732922198502014622181044316430797956822227270648481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20363604189422668521087523439516876732922198502014622181044316430797956822227270648481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20363604189422668521087523439516876732922198502014622181044316430797956822227270648481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P04AtanP3 * (q11EdgeS000G039082P04AtanDown ^ 2)) = q11EdgeS000G039082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P04AtanDown ^ 2) 3 q11EdgeS000G039082P04AtanP3 q11EdgeS000G039082P04AtanP4 q11EdgeS000G039082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_64586636a7c39edd : q11EdgeS000G039082P04AtanP5 = N3.frac (43258186505907780644441144296235994038019079939578717294345415554120709408718833651363901238687230485404649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G039082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P04AtanP5_exact : (q11EdgeS000G039082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G039082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G039082P04AtanP5 = N3.frac (43258186505907780644441144296235994038019079939578717294345415554120709408718833651363901238687230485404649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_64586636a7c39edd
  have hBridge2 : q11EdgeS000G039082P04AtanP4 = N3.frac (20363604189422668521087523439516876732922198502014622181044316430797956822227270648481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c843065f1437b749
  have hBridge3 : q11EdgeS000G039082P04AtanDown = N3.frac (46090013027) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46090013027 : Int) * (46090013027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2124289300829029702729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P04AtanDown ^ 2) = (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) := pow_two q11EdgeS000G039082P04AtanDown
  have hBridge10 : (q11EdgeS000G039082P04AtanDown ^ 2) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20363604189422668521087523439516876732922198502014622181044316430797956822227270648481 : Int) * (2124289300829029702729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (43258186505907780644441144296235994038019079939578717294345415554120709408718833651363901238687230485404649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P04AtanP4 * (q11EdgeS000G039082P04AtanDown ^ 2)) = N3.frac (43258186505907780644441144296235994038019079939578717294345415554120709408718833651363901238687230485404649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43258186505907780644441144296235994038019079939578717294345415554120709408718833651363901238687230485404649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (43258186505907780644441144296235994038019079939578717294345415554120709408718833651363901238687230485404649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P04AtanP4 * (q11EdgeS000G039082P04AtanDown ^ 2)) = q11EdgeS000G039082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P04AtanDown ^ 2) 4 q11EdgeS000G039082P04AtanP4 q11EdgeS000G039082P04AtanP5 q11EdgeS000G039082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c11c3a409e165849 : q11EdgeS000G039082P04AtanP6 = N3.frac (91892902767766606709321793898199334312072844762460489822441948045698504954827409566165033830333846436089491604479022533744587121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G039082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P04AtanP6_exact : (q11EdgeS000G039082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G039082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G039082P04AtanP6 = N3.frac (91892902767766606709321793898199334312072844762460489822441948045698504954827409566165033830333846436089491604479022533744587121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c11c3a409e165849
  have hBridge2 : q11EdgeS000G039082P04AtanP5 = N3.frac (43258186505907780644441144296235994038019079939578717294345415554120709408718833651363901238687230485404649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_64586636a7c39edd
  have hBridge3 : q11EdgeS000G039082P04AtanDown = N3.frac (46090013027) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46090013027 : Int) * (46090013027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2124289300829029702729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P04AtanDown ^ 2) = (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanDown) := pow_two q11EdgeS000G039082P04AtanDown
  have hBridge10 : (q11EdgeS000G039082P04AtanDown ^ 2) = N3.frac (2124289300829029702729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43258186505907780644441144296235994038019079939578717294345415554120709408718833651363901238687230485404649 : Int) * (2124289300829029702729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (91892902767766606709321793898199334312072844762460489822441948045698504954827409566165033830333846436089491604479022533744587121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P04AtanP5 * (q11EdgeS000G039082P04AtanDown ^ 2)) = N3.frac (91892902767766606709321793898199334312072844762460489822441948045698504954827409566165033830333846436089491604479022533744587121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91892902767766606709321793898199334312072844762460489822441948045698504954827409566165033830333846436089491604479022533744587121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (91892902767766606709321793898199334312072844762460489822441948045698504954827409566165033830333846436089491604479022533744587121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P04AtanP5 * (q11EdgeS000G039082P04AtanDown ^ 2)) = q11EdgeS000G039082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P04AtanDown ^ 2) 5 q11EdgeS000G039082P04AtanP5 q11EdgeS000G039082P04AtanP6 q11EdgeS000G039082P04AtanP5_exact hBridge19
def q11EdgeS000G039082P04AtanSeries : QI := ⟨((6477346916108869878155290595981442510273446902440163340292520834120722247755400839689657131314968481171340901334312786805310751094467616884989330320006540638773 : Rat) / (45045 * 2 ^ 520)), ((6477346916249489070955215909634612861862093764586512805511991364041209159671537305140877376522453788931426932942047232606463095971332862240068823890179508717003 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G039082P04AtanShifted : QI := ⟨((6477346916108869878155290595981442510273446902440163340292520834120722247755400839689657131314968481171340901334312786805310751094467616884989330320006540638773 : Rat) / (45045 * 2 ^ 520)), ((6477346916249489070955215909634612861862093764586512805511991364041209159671537305140877376522453788931426932942047232606463095971332862240068823890179508717003 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G039082P04AtanPositive : QI := ⟨((4508729007842492126798212806886506417500882638138357647287853260911740358180851743616415758621809330097074689140953079807978477522424841966551277621694601592731197966204593057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4508729007845174225064299143788259435653444706426834645786755101363131099382854659604360404063777367701020188163279024648858549653456610450300379135438785297671488279180155999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G039082P04AtanValue : QI := ⟨((840522890367 : Rat) / 549755813888), ((6566585081 : Rat) / 4294967296)⟩
private theorem root158SharedFracBridge_ede9e4d8e12a3f66 : q11EdgeS000G039082P04AtanSeries.lo = N3.frac (6477346916108869878155290595981442510273446902440163340292520834120722247755400839689657131314968481171340901334312786805310751094467616884989330320006540638773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f6fc1cfb99e665d : q11EdgeS000G039082P04AtanSeries.hi = N3.frac (6477346916249489070955215909634612861862093764586512805511991364041209159671537305140877376522453788931426932942047232606463095971332862240068823890179508717003) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P04AtanSeries_exact : atser q11EdgeS000G039082P04AtanRatio = q11EdgeS000G039082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G039082P04AtanRatio q11EdgeS000G039082P04AtanDown q11EdgeS000G039082P04AtanUp q11EdgeS000G039082P04AtanH0 q11EdgeS000G039082P04AtanP6 q11EdgeS000G039082P04AtanSeries
    q11EdgeS000G039082P04AtanDown_exact q11EdgeS000G039082P04AtanUp_exact q11EdgeS000G039082P04AtanH0_exact q11EdgeS000G039082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P04AtanDown = N3.frac (46090013027) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G039082P04AtanUp = N3.frac (11522503257) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G039082P04AtanH0 = N3.frac (8942260586151888838764915929432167904408405208830552348030773532124534085673353266276699648178989462295475546782158188619853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7387c59f2da9468a
  have hBridge7 : q11EdgeS000G039082P04AtanP6 = N3.frac (91892902767766606709321793898199334312072844762460489822441948045698504954827409566165033830333846436089491604479022533744587121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c11c3a409e165849
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (46090013027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46090013027 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G039082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (46090013027 : Int) * (8942260586151888838764915929432167904408405208830552348030773532124534085673353266276699648178989462295475546782158188619853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (412148906906569212379330877778088431427034686803294813156343789892506578994990386109466086571135941144894193274349618844663747920825031 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanH0) = N3.frac (412148906906569212379330877778088431427034686803294813156343789892506578994990386109466086571135941144894193274349618844663747920825031) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (46090013027 : Int) * (91892902767766606709321793898199334312072844762460489822441948045698504954827409566165033830333846436089491604479022533744587121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4235345085655207258928227083103016430286165498474752696489150302377501284682419353441210827671982689998382190988245280128514567497626425267 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanP6) = N3.frac (4235345085655207258928227083103016430286165498474752696489150302377501284682419353441210827671982689998382190988245280128514567497626425267) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4235345085655207258928227083103016430286165498474752696489150302377501284682419353441210827671982689998382190988245280128514567497626425267 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4235345085655207258928227083103016430286165498474752696489150302377501284682419353441210827671982689998382190988245280128514567497626425267 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanP6) / (13 : Rat)) = N3.frac (4235345085655207258928227083103016430286165498474752696489150302377501284682419353441210827671982689998382190988245280128514567497626425267) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((412148906906569212379330877778088431427034686803294813156343789892506578994990386109466086571135941144894193274349618844663747920825031 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4235345085655207258928227083103016430286165498474752696489150302377501284682419353441210827671982689998382190988245280128514567497626425267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6477346916108869878155290595981442510273446902440163340292520834120722247755400839689657131314968481171340901334312786805310751094467616884989330320006540638773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanH0) - ((q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanP6) / (13 : Rat))) = N3.frac (6477346916108869878155290595981442510273446902440163340292520834120722247755400839689657131314968481171340901334312786805310751094467616884989330320006540638773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((412148906906569212379330877778088431427034686803294813156343789892506578994990386109466086571135941144894193274349618844663747920825031 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4235345085655207258928227083103016430286165498474752696489150302377501284682419353441210827671982689998382190988245280128514567497626425267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6477346916108869907506232039572028814646060588344067202175647738550758434425212435165741034164134600518931937101152828494099334643007408175595283078557667739083 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanH0) + ((q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanP6) / (13 : Rat))) = N3.frac (6477346916108869907506232039572028814646060588344067202175647738550758434425212435165741034164134600518931937101152828494099334643007408175595283078557667739083) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11522503257 : Int) * 1099511627776 - (46090013027 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G039082P04AtanUp - q11EdgeS000G039082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6477346916108869907506232039572028814646060588344067202175647738550758434425212435165741034164134600518931937101152828494099334643007408175595283078557667739083 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6477346916249489070955215909634612861862093764586512805511991364041209159671537305140877376522453788931426932942047232606463095971332862240068823890179508717003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanH0) + ((q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G039082P04AtanUp - q11EdgeS000G039082P04AtanDown)) = N3.frac (6477346916249489070955215909634612861862093764586512805511991364041209159671537305140877376522453788931426932942047232606463095971332862240068823890179508717003) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G039082P04AtanSeries.lo = N3.frac (6477346916108869878155290595981442510273446902440163340292520834120722247755400839689657131314968481171340901334312786805310751094467616884989330320006540638773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ede9e4d8e12a3f66
  have hBridge52 : q11EdgeS000G039082P04AtanSeries.hi = N3.frac (6477346916249489070955215909634612861862093764586512805511991364041209159671537305140877376522453788931426932942047232606463095971332862240068823890179508717003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f6fc1cfb99e665d
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6477346916108869878155290595981442510273446902440163340292520834120722247755400839689657131314968481171340901334312786805310751094467616884989330320006540638773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6477346916108869878155290595981442510273446902440163340292520834120722247755400839689657131314968481171340901334312786805310751094467616884989330320006540638773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanH0) - ((q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanP6) / (13 : Rat))) = q11EdgeS000G039082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6477346916249489070955215909634612861862093764586512805511991364041209159671537305140877376522453788931426932942047232606463095971332862240068823890179508717003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6477346916249489070955215909634612861862093764586512805511991364041209159671537305140877376522453788931426932942047232606463095971332862240068823890179508717003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanH0) + ((q11EdgeS000G039082P04AtanDown * q11EdgeS000G039082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G039082P04AtanUp - q11EdgeS000G039082P04AtanDown)) = q11EdgeS000G039082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6dee7cc0c24b72a5 : q11EdgeS000G039082P04AtanShifted.lo = N3.frac (6477346916108869878155290595981442510273446902440163340292520834120722247755400839689657131314968481171340901334312786805310751094467616884989330320006540638773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f1c5785721852c4 : q11EdgeS000G039082P04AtanShifted.hi = N3.frac (6477346916249489070955215909634612861862093764586512805511991364041209159671537305140877376522453788931426932942047232606463095971332862240068823890179508717003) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P04AtanShifted_exact : atanS q11EdgeS000G039082P04AtanReduced = q11EdgeS000G039082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G039082P04AtanReduced q11EdgeS000G039082P04AtanRatio q11EdgeS000G039082P04AtanIndex q11EdgeS000G039082P04AtanSeries q11EdgeS000G039082P04AtanShifted
    q11EdgeS000G039082P04AtanIndex_exact q11EdgeS000G039082P04AtanRatio_exact q11EdgeS000G039082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P04AtanSeries.lo = N3.frac (6477346916108869878155290595981442510273446902440163340292520834120722247755400839689657131314968481171340901334312786805310751094467616884989330320006540638773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ede9e4d8e12a3f66
  have hBridge5 : q11EdgeS000G039082P04AtanSeries.hi = N3.frac (6477346916249489070955215909634612861862093764586512805511991364041209159671537305140877376522453788931426932942047232606463095971332862240068823890179508717003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f6fc1cfb99e665d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6477346916108869878155290595981442510273446902440163340292520834120722247755400839689657131314968481171340901334312786805310751094467616884989330320006540638773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6477346916108869878155290595981442510273446902440163340292520834120722247755400839689657131314968481171340901334312786805310751094467616884989330320006540638773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G039082P04AtanSeries.lo) = N3.frac (6477346916108869878155290595981442510273446902440163340292520834120722247755400839689657131314968481171340901334312786805310751094467616884989330320006540638773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6477346916249489070955215909634612861862093764586512805511991364041209159671537305140877376522453788931426932942047232606463095971332862240068823890179508717003 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6477346916249489070955215909634612861862093764586512805511991364041209159671537305140877376522453788931426932942047232606463095971332862240068823890179508717003 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G039082P04AtanSeries.hi) = N3.frac (6477346916249489070955215909634612861862093764586512805511991364041209159671537305140877376522453788931426932942047232606463095971332862240068823890179508717003) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G039082P04AtanShifted.lo = N3.frac (6477346916108869878155290595981442510273446902440163340292520834120722247755400839689657131314968481171340901334312786805310751094467616884989330320006540638773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6dee7cc0c24b72a5
  have hBridge17 : q11EdgeS000G039082P04AtanShifted.hi = N3.frac (6477346916249489070955215909634612861862093764586512805511991364041209159671537305140877376522453788931426932942047232606463095971332862240068823890179508717003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f1c5785721852c4
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6477346916108869878155290595981442510273446902440163340292520834120722247755400839689657131314968481171340901334312786805310751094467616884989330320006540638773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6477346916108869878155290595981442510273446902440163340292520834120722247755400839689657131314968481171340901334312786805310751094467616884989330320006540638773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G039082P04AtanSeries.lo) = q11EdgeS000G039082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6477346916249489070955215909634612861862093764586512805511991364041209159671537305140877376522453788931426932942047232606463095971332862240068823890179508717003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6477346916249489070955215909634612861862093764586512805511991364041209159671537305140877376522453788931426932942047232606463095971332862240068823890179508717003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G039082P04AtanSeries.hi) = q11EdgeS000G039082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G039082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b92ddd5cdb00d343 : q11EdgeS000G039082P04AtanPositive.lo = N3.frac (4508729007842492126798212806886506417500882638138357647287853260911740358180851743616415758621809330097074689140953079807978477522424841966551277621694601592731197966204593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_607d146d242b7309 : q11EdgeS000G039082P04AtanPositive.hi = N3.frac (4508729007845174225064299143788259435653444706426834645786755101363131099382854659604360404063777367701020188163279024648858549653456610450300379135438785297671488279180155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G039082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P04AtanPositive_exact : atanP q11EdgeS000G039082P04AtanMagnitude = q11EdgeS000G039082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G039082P04AtanMagnitude q11EdgeS000G039082P04AtanReduced q11EdgeS000G039082P04AtanShifted q11EdgeS000G039082P04AtanPositive
    q11EdgeS000G039082P04AtanReduced_exact q11EdgeS000G039082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P04AtanMagnitude = N3.frac (8277866205781175095051) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (1 : Int) * 346996749850000000000 < (8277866205781175095051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7930869455931175095050 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G039082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G039082P04AtanShifted.lo = N3.frac (6477346916108869878155290595981442510273446902440163340292520834120722247755400839689657131314968481171340901334312786805310751094467616884989330320006540638773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6dee7cc0c24b72a5
  have hBridge24 : q11EdgeS000G039082P04AtanShifted.hi = N3.frac (6477346916249489070955215909634612861862093764586512805511991364041209159671537305140877376522453788931426932942047232606463095971332862240068823890179508717003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f1c5785721852c4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6477346916249489070955215909634612861862093764586512805511991364041209159671537305140877376522453788931426932942047232606463095971332862240068823890179508717003 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4508729007842492126798212806886506417500882638138357647287853260911740358180851743616415758621809330097074689140953079807978477522424841966551277621694601592731197966204593057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082P04AtanShifted.hi) = N3.frac (4508729007842492126798212806886506417500882638138357647287853260911740358180851743616415758621809330097074689140953079807978477522424841966551277621694601592731197966204593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6477346916108869878155290595981442510273446902440163340292520834120722247755400839689657131314968481171340901334312786805310751094467616884989330320006540638773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4508729007845174225064299143788259435653444706426834645786755101363131099382854659604360404063777367701020188163279024648858549653456610450300379135438785297671488279180155999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082P04AtanShifted.lo) = N3.frac (4508729007845174225064299143788259435653444706426834645786755101363131099382854659604360404063777367701020188163279024648858549653456610450300379135438785297671488279180155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G039082P04AtanPositive.lo = N3.frac (4508729007842492126798212806886506417500882638138357647287853260911740358180851743616415758621809330097074689140953079807978477522424841966551277621694601592731197966204593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b92ddd5cdb00d343
  have hBridge46 : q11EdgeS000G039082P04AtanPositive.hi = N3.frac (4508729007845174225064299143788259435653444706426834645786755101363131099382854659604360404063777367701020188163279024648858549653456610450300379135438785297671488279180155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_607d146d242b7309
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4508729007842492126798212806886506417500882638138357647287853260911740358180851743616415758621809330097074689140953079807978477522424841966551277621694601592731197966204593057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4508729007842492126798212806886506417500882638138357647287853260911740358180851743616415758621809330097074689140953079807978477522424841966551277621694601592731197966204593057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082P04AtanShifted.hi) = q11EdgeS000G039082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4508729007845174225064299143788259435653444706426834645786755101363131099382854659604360404063777367701020188163279024648858549653456610450300379135438785297671488279180155999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4508729007845174225064299143788259435653444706426834645786755101363131099382854659604360404063777367701020188163279024648858549653456610450300379135438785297671488279180155999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082P04AtanShifted.lo) = q11EdgeS000G039082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G039082P04AtanValue_exact : atanI q11EdgeS000G039082P04AtanArgument = q11EdgeS000G039082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G039082P04AtanArgument q11EdgeS000G039082P04AtanMagnitude q11EdgeS000G039082P04AtanPositive q11EdgeS000G039082P04AtanValue
    q11EdgeS000G039082P04AtanMagnitude_exact q11EdgeS000G039082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P04AtanArgument = N3.frac (8277866205781175095051) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (0 : Int) * 346996749850000000000 ≤ (8277866205781175095051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8277866205781175095051 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G039082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082P04AtanPositive.lo = N3.frac (4508729007842492126798212806886506417500882638138357647287853260911740358180851743616415758621809330097074689140953079807978477522424841966551277621694601592731197966204593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b92ddd5cdb00d343
  have hBridge10 : q11EdgeS000G039082P04AtanPositive.hi = N3.frac (4508729007845174225064299143788259435653444706426834645786755101363131099382854659604360404063777367701020188163279024648858549653456610450300379135438785297671488279180155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_607d146d242b7309
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1681045780734 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4508729007842492126798212806886506417500882638138357647287853260911740358180851743616415758621809330097074689140953079807978477522424841966551277621694601592731197966204593057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2378279192336384989252975181273202496296825569968032840149628447634375843586635952820756027939866408134092390459604534186068004310591716529410620086402299840112748749737951232 rfl
  have hInt13 : (4508729007842492126798212806886506417500882638138357647287853260911740358180851743616415758621809330097074689140953079807978477522424841966551277621694601592731197966204593057 : Int) * 1099511627776 < ((1681045780734 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 570718406317249221441907416598781579935147249312164228695868745883431093594335353673581998236540647043141423270914333786135822111596434072333050418866538559887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G039082P04AtanPositive.lo) = N3.frac (1681045780734) 1099511627776 := root129_rdn_cert (1681045780734 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1681045780736 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4508729007845174225064299143788259435653444706426834645786755101363131099382854659604360404063777367701020188163279024648858549653456610450300379135438785297671488279180155999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2378279824082526242357690160245614428801467714150106914455007716145945895809256948807873972641953782983074754362323083404897105823353574482000011452406556345878453218101428223 rfl
  have hInt17 : (4508729007845174225064299143788259435653444706426834645786755101363131099382854659604360404063777367701020188163279024648858549653456610450300379135438785297671488279180155999 : Int) * 1099511627776 ≤ (1681045780736 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 570717774571107968337192437626369647430505105130090154390489477371861041371714357686464053534453272194159059368195784567306720598834576119743659052862282054121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G039082P04AtanPositive.hi) = N3.frac (1681045780736) 1099511627776 := root129_rup_cert (1681045780736 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G039082P04AtanValue.lo = N3.frac (840522890367) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G039082P04AtanValue.hi = N3.frac (6566585081) (4294967296) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1681045780734 : Int) * 549755813888 = (840522890367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G039082P04AtanPositive.lo) = q11EdgeS000G039082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1681045780736 : Int) * 4294967296 = (6566585081 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G039082P04AtanPositive.hi) = q11EdgeS000G039082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G039082P04 : EV := ⟨⟨((-785299985667 : Rat) / 1099511627776), ((-785299984391 : Rat) / 1099511627776)⟩, ⟨((277135829337 : Rat) / 549755813888), ((1108543318889 : Rat) / 2199023255552)⟩, ⟨((840522890367 : Rat) / 549755813888), ((6566585081 : Rat) / 4294967296)⟩⟩
theorem q11EdgeS000G039082P04AtU_exact : edge q11EdgeS000G039082P04U q11EdgeS000G039082Y = q11EdgeS000G039082P04 := by
  refine q11Edge082_exact q11EdgeS000G039082P04U q11EdgeS000G039082Y q11EdgeS000G039082P04LogArgument q11EdgeS000G039082P04AtanArgument q11EdgeS000G039082P04LogValue q11EdgeS000G039082P04AtanValue q11EdgeS000G039082P04
    q11EdgeS000G039082P04LogArgument_exact q11EdgeS000G039082P04AtanArgument_exact q11EdgeS000G039082P04LogValue_exact q11EdgeS000G039082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P04U = N3.frac (8277866205781175095051) (5004592084224422245000) := rfl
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
  have hInt18 : (0 : Int) * 5004592084224422245000 ≤ (8277866205781175095051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8277866205781175095051 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G039082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000918416844884449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000918416844884448 rfl
  have hInt22 : (0 : Int) * 1000918416844884449 ≤ (69399349970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69399349970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G039082P04LogValue.lo = N3.frac (277135829337) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G039082P04LogValue.hi = N3.frac (1108543318889) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (277135829337 : Int) * (549755813888 : Int) = (277135829337 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P04LogValue.lo) = N3.frac (277135829337) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1108543318889 : Int) * (2199023255552 : Int) = (1108543318889 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P04LogValue.hi) = N3.frac (1108543318889) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G039082P04AtanValue.lo = N3.frac (840522890367) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G039082P04AtanValue.hi = N3.frac (6566585081) (4294967296) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((277135829337 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-272619984551 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P04LogValue.lo) - (1 : Rat)) = N3.frac (-272619984551) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8277866205781175095051 : Int) * (-272619984551 : Int) * (2751303594440239496546547138560000 : Int) = (-2256711757135308941299429576557101 : Int) * 5004592084224422245000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2256711757135308941299429576557101) (2751303594440239496546547138560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4298911866312874213353979904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (69399349970000000 : Int) * (840522890367 : Int) * (4298911866312874213353979904 : Int) = (455716736143557615148359375 : Int) * 1000918416844884449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G039082Y * q11EdgeS000G039082P04AtanValue.lo) = N3.frac (455716736143557615148359375) (4298911866312874213353979904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4298911866312874213353979904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2256711757135308941299429576557101 : Int) * 4298911866312874213353979904 + (455716736143557615148359375 : Int) * 2751303594440239496546547138560000) * (2751303594440239496546547138560000 : Int) = (-1965053046003432067604479576557101 : Int) * 2751303594440239496546547138560000 * 4298911866312874213353979904 := rfl
  have hBridge57 : ((q11EdgeS000G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P04AtanValue.lo)) = N3.frac (-1965053046003432067604479576557101) (2751303594440239496546547138560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1108543318889 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1090479936663 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1090479936663) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11005214377760957986186188554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8277866205781175095051 : Int) * (-1090479936663 : Int) * (11005214377760957986186188554240000 : Int) = (-9026847015785043942088927484754813 : Int) * 5004592084224422245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9026847015785043942088927484754813) (11005214377760957986186188554240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (33585248955569329791827968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (69399349970000000 : Int) * (6566585081 : Int) * (33585248955569329791827968 : Int) = (3560287001125779668515625 : Int) * 1000918416844884449 * 4294967296 := rfl
  have hBridge72 : (q11EdgeS000G039082Y * q11EdgeS000G039082P04AtanValue.hi) = N3.frac (3560287001125779668515625) (33585248955569329791827968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11005214377760957986186188554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (33585248955569329791827968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11005214377760957986186188554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9026847015785043942088927484754813 : Int) * 33585248955569329791827968 + (3560287001125779668515625 : Int) * 11005214377760957986186188554240000) * (11005214377760957986186188554240000 : Int) = (-7860212171256148460309727484754813 : Int) * 11005214377760957986186188554240000 * 33585248955569329791827968 := rfl
  have hBridge77 : ((q11EdgeS000G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P04AtanValue.hi)) = N3.frac (-7860212171256148460309727484754813) (11005214377760957986186188554240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2751303594440239496546547138560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-785299985667 : Int) * 2751303594440239496546547138560000 ≤ (-1965053046003432067604479576557101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2065053591612147739862532697882624 rfl
  have hInt80 : (-1965053046003432067604479576557101 : Int) * 1099511627776 < ((-785299985667 : Int)+1) * 2751303594440239496546547138560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 686250002828091756684014440677375 rfl
  have hBridge81 : (rdn ((q11EdgeS000G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P04AtanValue.lo))) = N3.frac (-785299985667) 1099511627776 := root129_rdn_cert (-785299985667 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11005214377760957986186188554240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-785299984391 : Int)-1) * 11005214377760957986186188554240000 < (-7860212171256148460309727484754813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3719226215517027360910379541594111 rfl
  have hInt84 : (-7860212171256148460309727484754813 : Int) * 1099511627776 ≤ (-785299984391 : Int) * 11005214377760957986186188554240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7285988162243930625275809012645888 rfl
  have hBridge85 : (rup ((q11EdgeS000G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P04AtanValue.hi))) = N3.frac (-785299984391) 1099511627776 := root129_rup_cert (-785299984391 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G039082P04.g.lo = N3.frac (-785299985667) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-785299985667 : Int) * 1099511627776 = (-785299985667 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P04AtanValue.lo))) = q11EdgeS000G039082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G039082P04.g.hi = N3.frac (-785299984391) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-785299984391 : Int) * 1099511627776 = (-785299984391 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P04AtanValue.hi))) = q11EdgeS000G039082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G039082P04.l.lo = N3.frac (277135829337) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (277135829337 : Int) * 549755813888 = (277135829337 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P04LogValue.lo) = q11EdgeS000G039082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G039082P04.l.hi = N3.frac (1108543318889) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1108543318889 : Int) * 2199023255552 = (1108543318889 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P04LogValue.hi) = q11EdgeS000G039082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G039082P04.a.lo = N3.frac (840522890367) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (840522890367 : Int) * 549755813888 = (840522890367 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G039082P04AtanValue.lo = q11EdgeS000G039082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G039082P04.a.hi = N3.frac (6566585081) (4294967296) := rfl
  have hInt112 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (6566585081 : Int) * 4294967296 = (6566585081 : Int) * 4294967296 := rfl
  have hBridge115 : q11EdgeS000G039082P04AtanValue.hi = q11EdgeS000G039082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G039082P04_exact : edge (q11EdgeS000G039082X - pinnedEdge 4) q11EdgeS000G039082Y = q11EdgeS000G039082P04 := by
  rw [q11EdgeS000G039082P04U_exact]
  exact q11EdgeS000G039082P04AtU_exact

end Li2Lean.P0.Q11Data
end
