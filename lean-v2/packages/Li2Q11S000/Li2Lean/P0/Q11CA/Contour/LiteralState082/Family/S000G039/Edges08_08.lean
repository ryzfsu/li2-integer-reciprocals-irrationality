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
def q11EdgeS000G039082P08U : Rat := ((5775570163668963972551 : Rat) / 5004592084224422245000)
def q11EdgeS000G039082P08LogArgument : Rat := ((33477617459869606764445025988197215081447601 : Rat) / 25045941929481746637651382504050840025000000)
def q11EdgeS000G039082P08AtanArgument : Rat := ((5775570163668963972551 : Rat) / 346996749850000000000)
theorem q11EdgeS000G039082P08U_exact : q11EdgeS000G039082X - pinnedEdge 8 = q11EdgeS000G039082P08U := by
  have hBridge1 : q11EdgeS000G039082X = N3.frac (12031310268949491778801) (5004592084224422245000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031310268949491778801 : Int) * 32 - (40 : Int) * 5004592084224422245000) * (5004592084224422245000 : Int) = (5775570163668963972551 : Int) * 5004592084224422245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G039082X - pinnedEdge 8) = N3.frac (5775570163668963972551) (5004592084224422245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G039082P08U = N3.frac (5775570163668963972551) (5004592084224422245000) := rfl
  have hInt9 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5775570163668963972551 : Int) * 5004592084224422245000 = (5775570163668963972551 : Int) * 5004592084224422245000 := rfl
  have hBridge12 : (q11EdgeS000G039082X - pinnedEdge 8) = q11EdgeS000G039082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G039082P08LogArgument_exact : q11EdgeS000G039082P08U ^ 2 + q11EdgeS000G039082Y ^ 2 = q11EdgeS000G039082P08LogArgument := by
  have hBridge1 : q11EdgeS000G039082P08U = N3.frac (5775570163668963972551) (5004592084224422245000) := rfl
  have hInt2 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5775570163668963972551 : Int) * (5775570163668963972551 : Int) * (25045941929481746637651382504050840025000000 : Int) = (33357210715463143289422525988197215081447601 : Int) * 5004592084224422245000 * 5004592084224422245000 := rfl
  have hBridge6 : (q11EdgeS000G039082P08U * q11EdgeS000G039082P08U) = N3.frac (33357210715463143289422525988197215081447601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P08U ^ 2) = (q11EdgeS000G039082P08U * q11EdgeS000G039082P08U) := pow_two q11EdgeS000G039082P08U
  have hBridge8 : (q11EdgeS000G039082P08U ^ 2) = N3.frac (33357210715463143289422525988197215081447601) (25045941929481746637651382504050840025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33357210715463143289422525988197215081447601 : Int) * 1001837677179269865506055300162033601 + (4816269776258539000900000000000000 : Int) * 25045941929481746637651382504050840025000000) * (25045941929481746637651382504050840025000000 : Int) = (33477617459869606764445025988197215081447601 : Int) * 25045941929481746637651382504050840025000000 * 1001837677179269865506055300162033601 := rfl
  have hBridge21 : ((q11EdgeS000G039082P08U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = N3.frac (33477617459869606764445025988197215081447601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G039082P08LogArgument = N3.frac (33477617459869606764445025988197215081447601) (25045941929481746637651382504050840025000000) := rfl
  have hInt23 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33477617459869606764445025988197215081447601 : Int) * 25045941929481746637651382504050840025000000 = (33477617459869606764445025988197215081447601 : Int) * 25045941929481746637651382504050840025000000 := rfl
  have hBridge26 : ((q11EdgeS000G039082P08U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = q11EdgeS000G039082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G039082P08AtanArgument_exact : q11EdgeS000G039082P08U / q11EdgeS000G039082Y = q11EdgeS000G039082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G039082P08U = N3.frac (5775570163668963972551) (5004592084224422245000) := rfl
  have hBridge2 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69399349970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5775570163668963972551 : Int) * 1000918416844884449 * (346996749850000000000 : Int) = (5775570163668963972551 : Int) * 5004592084224422245000 * (69399349970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G039082P08U / q11EdgeS000G039082Y) = N3.frac (5775570163668963972551) (346996749850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G039082P08AtanArgument = N3.frac (5775570163668963972551) (346996749850000000000) := rfl
  have hInt10 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5775570163668963972551 : Int) * 346996749850000000000 = (5775570163668963972551 : Int) * 346996749850000000000 := rfl
  have hBridge13 : (q11EdgeS000G039082P08U / q11EdgeS000G039082Y) = q11EdgeS000G039082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G039082P08LogK : Int := 1
def q11EdgeS000G039082P08LogDown : Rat := ((367415106317 : Rat) / 549755813888)
def q11EdgeS000G039082P08LogUp : Rat := ((734830212635 : Rat) / 1099511627776)
def q11EdgeS000G039082P08LogY : Rat := ((-182340707571 : Rat) / 917170920205)
theorem q11EdgeS000G039082P08LogK_exact : logRed q11EdgeS000G039082P08LogArgument = q11EdgeS000G039082P08LogK := by
  have hBridge1 : q11EdgeS000G039082P08LogArgument = N3.frac (33477617459869606764445025988197215081447601) (25045941929481746637651382504050840025000000) := rfl
  have hInt2 : (25045941929481746637651382504050840025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9831374243903200577374114269990847063312401 : Int) * 33477617459869606764445025988197215081447601 + (-13141090359823275201743341676577442961281007 : Int) * 25045941929481746637651382504050840025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G039082P08LogArgument.num = (33477617459869606764445025988197215081447601 : Int) ∧ q11EdgeS000G039082P08LogArgument.den = (25045941929481746637651382504050840025000000 : Nat) := N3.canonical hInt2 (9831374243903200577374114269990847063312401) (-13141090359823275201743341676577442961281007) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33477617459869606764445025988197215081447601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33477617459869606764445025988197215081447601 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33477617459869606764445025988197215081447601 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25045941929481746637651382504050840025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25045941929481746637651382504050840025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25045941929481746637651382504050840025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33477617459869606764445025988197215081447601 : Int) * 1 * (25045941929481746637651382504050840025000000 : Int) = (33477617459869606764445025988197215081447601 : Int) * 25045941929481746637651382504050840025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G039082P08LogArgument / pow2z (0 : Int)) = N3.frac (33477617459869606764445025988197215081447601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25045941929481746637651382504050840025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25045941929481746637651382504050840024999999 rfl
  have hInt41 : (4 : Int) * 25045941929481746637651382504050840025000000 < (33477617459869606764445025988197215081447601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249084661681833742729547948388285144342802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G039082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G039082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G039082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33477617459869606764445025988197215081447601 : Int) - (Nat.log2 25045941929481746637651382504050840025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G039082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G039082P08LogDown_exact : rdn (q11EdgeS000G039082P08LogArgument / pow2z q11EdgeS000G039082P08LogK) = q11EdgeS000G039082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G039082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G039082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P08LogArgument = N3.frac (33477617459869606764445025988197215081447601) (25045941929481746637651382504050840025000000) := rfl
  have hInt10 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50091883858963493275302765008101680050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33477617459869606764445025988197215081447601 : Int) * 1 * (50091883858963493275302765008101680050000000 : Int) = (33477617459869606764445025988197215081447601 : Int) * 25045941929481746637651382504050840025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P08LogArgument / pow2z q11EdgeS000G039082P08LogK) = N3.frac (33477617459869606764445025988197215081447601) (50091883858963493275302765008101680050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50091883858963493275302765008101680050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734830212634 : Int) * 50091883858963493275302765008101680050000000 ≤ (33477617459869606764445025988197215081447601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43693459949811213917850634078292442260165376 rfl
  have hInt18 : (33477617459869606764445025988197215081447601 : Int) * 1099511627776 < ((734830212634 : Int)+1) * 50091883858963493275302765008101680050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6398423909152279357452130929809237789834623 rfl
  have hBridge19 : (rdn (q11EdgeS000G039082P08LogArgument / pow2z q11EdgeS000G039082P08LogK)) = N3.frac (734830212634) 1099511627776 := root129_rdn_cert (734830212634 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082P08LogDown = N3.frac (367415106317) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734830212634 : Int) * 549755813888 = (367415106317 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G039082P08LogArgument / pow2z q11EdgeS000G039082P08LogK)) = q11EdgeS000G039082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082P08LogUp_exact : rup (q11EdgeS000G039082P08LogArgument / pow2z q11EdgeS000G039082P08LogK) = q11EdgeS000G039082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G039082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G039082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P08LogArgument = N3.frac (33477617459869606764445025988197215081447601) (25045941929481746637651382504050840025000000) := rfl
  have hInt10 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50091883858963493275302765008101680050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33477617459869606764445025988197215081447601 : Int) * 1 * (50091883858963493275302765008101680050000000 : Int) = (33477617459869606764445025988197215081447601 : Int) * 25045941929481746637651382504050840025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P08LogArgument / pow2z q11EdgeS000G039082P08LogK) = N3.frac (33477617459869606764445025988197215081447601) (50091883858963493275302765008101680050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50091883858963493275302765008101680050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734830212635 : Int)-1) * 50091883858963493275302765008101680050000000 < (33477617459869606764445025988197215081447601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43693459949811213917850634078292442260165375 rfl
  have hInt18 : (33477617459869606764445025988197215081447601 : Int) * 1099511627776 ≤ (734830212635 : Int) * 50091883858963493275302765008101680050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6398423909152279357452130929809237789834624 rfl
  have hBridge19 : (rup (q11EdgeS000G039082P08LogArgument / pow2z q11EdgeS000G039082P08LogK)) = N3.frac (734830212635) 1099511627776 := root129_rup_cert (734830212635 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082P08LogUp = N3.frac (734830212635) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734830212635 : Int) * 1099511627776 = (734830212635 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G039082P08LogArgument / pow2z q11EdgeS000G039082P08LogK)) = q11EdgeS000G039082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082P08LogY_exact : logCoordinate q11EdgeS000G039082P08LogDown = q11EdgeS000G039082P08LogY := by
  have hBridge1 : q11EdgeS000G039082P08LogDown = N3.frac (367415106317) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((367415106317 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182340707571 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G039082P08LogDown - (1 : Rat)) = N3.frac (-182340707571) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((367415106317 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (917170920205 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G039082P08LogDown + (1 : Rat)) = N3.frac (917170920205) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182340707571 : Int) * 549755813888 * (917170920205 : Int) = (-182340707571 : Int) * 549755813888 * (917170920205 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G039082P08LogDown - (1 : Rat)) / (q11EdgeS000G039082P08LogDown + (1 : Rat))) = N3.frac (-182340707571) (917170920205) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G039082P08LogDown = ((q11EdgeS000G039082P08LogDown - (1 : Rat)) / (q11EdgeS000G039082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G039082P08LogDown = N3.frac (-182340707571) (917170920205) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G039082P08LogY = N3.frac (-182340707571) (917170920205) := rfl
  have hInt23 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182340707571 : Int) * 917170920205 = (-182340707571 : Int) * 917170920205 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G039082P08LogDown = q11EdgeS000G039082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G039082P08LogH0 : Rat := ((2988291834219086693182567284119050916866681008114746045890873084826243589036754588839596986845148966565399615586719866612 : Rat) / 2948497782507310969771245188446363750591685041111249523041393402363015243662397295835430074961841396079843835418037109375)
def q11EdgeS000G039082P08LogH1 : Rat := ((3590642303022490428829417730044568699952494110422673847276978943624161527348421965793568962076871 : Rat) / 10515296115308866218145431412162915392537430426288308366091702037663353883598895254359095133203125)
def q11EdgeS000G039082P08LogH2 : Rat := ((857628068713307043618468516375366699116646967870665489501402139184910752 : Rat) / 4166771637205378025192339528805040344813327733690923348397991875901359375)
def q11EdgeS000G039082P08LogH3 : Rat := ((730078311669761175402997181071324140057725238997 : Rat) / 4953351485178564212802622746205102877752982704375)
def q11EdgeS000G039082P08LogH4 : Rat := ((868405515300362516376604 : Rat) / 7570822471827178295178225)
def q11EdgeS000G039082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082P08LogP1 : Rat := ((33248133637492936720041 : Rat) / 841202496869686477242025)
def q11EdgeS000G039082P08LogP2 : Rat := ((1105438390376589299654258234848198779211041681 : Rat) / 707621640739794887543231820886443268250426100625)
def q11EdgeS000G039082P08LogP3 : Rat := ((36753763331255926965528654156504750769553856627626195020963079028921 : Rat) / 595253091029339717884619932686434334973332533384417621199713125128765625)
def q11EdgeS000G039082P08LogP4 : Rat := ((1221994034918384638343881060163754207263013709353231926869728494078004141329153589119305761 : Rat) / 500728386443279343721211019626805494882734782204205160290081049412540661123756916874242625390625)
def q11EdgeS000G039082P08LogP5 : Rat := ((40629020977185662575307607596313009718741018601220476020121143090526171133314142988967274658783176324658335456201 : Rat) / 421213968929615852824463598349480535798812148730178503291627628909002177666056756547918582137405913725691976488291015625)
def q11EdgeS000G039082P08LogP6 : Rat := ((1350839119009972773803187798945934792855542400862414351654954657611860536280879969538636693865965026669762192003415053562787416354424241 : Rat) / 354326242379983396520636811629173030060521677696423732585117853746064377163012032452195690032600249476638423817992382806854245739236836181640625)
theorem q11EdgeS000G039082P08LogH6_exact : hsum (q11EdgeS000G039082P08LogY ^ 2) 6 0 = q11EdgeS000G039082P08LogH6 := by
  have hBridge1 : q11EdgeS000G039082P08LogY = N3.frac (-182340707571) (917170920205) := rfl
  have hInt2 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182340707571 : Int) * (-182340707571 : Int) * (841202496869686477242025 : Int) = (33248133637492936720041 : Int) * 917170920205 * 917170920205 := rfl
  have hBridge6 : (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) = N3.frac (33248133637492936720041) (841202496869686477242025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P08LogY ^ 2) = (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) := pow_two q11EdgeS000G039082P08LogY
  have hBridge8 : (q11EdgeS000G039082P08LogY ^ 2) = N3.frac (33248133637492936720041) (841202496869686477242025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G039082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G039082P08LogH5_exact : hsum (q11EdgeS000G039082P08LogY ^ 2) 5 1 = q11EdgeS000G039082P08LogH5 := by
  have hBridge1 : q11EdgeS000G039082P08LogY = N3.frac (-182340707571) (917170920205) := rfl
  have hInt2 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182340707571 : Int) * (-182340707571 : Int) * (841202496869686477242025 : Int) = (33248133637492936720041 : Int) * 917170920205 * 917170920205 := rfl
  have hBridge6 : (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) = N3.frac (33248133637492936720041) (841202496869686477242025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P08LogY ^ 2) = (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) := pow_two q11EdgeS000G039082P08LogY
  have hBridge8 : (q11EdgeS000G039082P08LogY ^ 2) = N3.frac (33248133637492936720041) (841202496869686477242025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33248133637492936720041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 841202496869686477242025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G039082P08LogY ^ 2) * q11EdgeS000G039082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082P08LogY ^ 2) * q11EdgeS000G039082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082P08LogY ^ 2) * q11EdgeS000G039082P08LogH6)) = q11EdgeS000G039082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P08LogY ^ 2) 5 0 q11EdgeS000G039082P08LogH6 q11EdgeS000G039082P08LogH5 q11EdgeS000G039082P08LogH6_exact hBridge32
theorem q11EdgeS000G039082P08LogH4_exact : hsum (q11EdgeS000G039082P08LogY ^ 2) 4 2 = q11EdgeS000G039082P08LogH4 := by
  have hBridge1 : q11EdgeS000G039082P08LogY = N3.frac (-182340707571) (917170920205) := rfl
  have hInt2 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182340707571 : Int) * (-182340707571 : Int) * (841202496869686477242025 : Int) = (33248133637492936720041 : Int) * 917170920205 * 917170920205 := rfl
  have hBridge6 : (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) = N3.frac (33248133637492936720041) (841202496869686477242025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P08LogY ^ 2) = (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) := pow_two q11EdgeS000G039082P08LogY
  have hBridge8 : (q11EdgeS000G039082P08LogY ^ 2) = N3.frac (33248133637492936720041) (841202496869686477242025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P08LogH4 = N3.frac (868405515300362516376604) (7570822471827178295178225) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33248133637492936720041 : Int) * (1 : Int) * (841202496869686477242025 : Int) = (3022557603408448792731 : Int) * 841202496869686477242025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G039082P08LogY ^ 2) * q11EdgeS000G039082P08LogH5) = N3.frac (3022557603408448792731) (841202496869686477242025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7570822471827178295178225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 841202496869686477242025 + (3022557603408448792731 : Int) * 9) * (7570822471827178295178225 : Int) = (868405515300362516376604 : Int) * 9 * 841202496869686477242025 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082P08LogY ^ 2) * q11EdgeS000G039082P08LogH5)) = N3.frac (868405515300362516376604) (7570822471827178295178225) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7570822471827178295178225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7570822471827178295178225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (868405515300362516376604 : Int) * 7570822471827178295178225 = (868405515300362516376604 : Int) * 7570822471827178295178225 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082P08LogY ^ 2) * q11EdgeS000G039082P08LogH5)) = q11EdgeS000G039082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P08LogY ^ 2) 4 1 q11EdgeS000G039082P08LogH5 q11EdgeS000G039082P08LogH4 q11EdgeS000G039082P08LogH5_exact hBridge32
theorem q11EdgeS000G039082P08LogH3_exact : hsum (q11EdgeS000G039082P08LogY ^ 2) 3 3 = q11EdgeS000G039082P08LogH3 := by
  have hBridge1 : q11EdgeS000G039082P08LogY = N3.frac (-182340707571) (917170920205) := rfl
  have hInt2 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182340707571 : Int) * (-182340707571 : Int) * (841202496869686477242025 : Int) = (33248133637492936720041 : Int) * 917170920205 * 917170920205 := rfl
  have hBridge6 : (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) = N3.frac (33248133637492936720041) (841202496869686477242025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P08LogY ^ 2) = (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) := pow_two q11EdgeS000G039082P08LogY
  have hBridge8 : (q11EdgeS000G039082P08LogY ^ 2) = N3.frac (33248133637492936720041) (841202496869686477242025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P08LogH3 = N3.frac (730078311669761175402997181071324140057725238997) (4953351485178564212802622746205102877752982704375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P08LogH4 = N3.frac (868405515300362516376604) (7570822471827178295178225) := rfl
  have hInt19 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7570822471827178295178225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (707621640739794887543231820886443268250426100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33248133637492936720041 : Int) * (868405515300362516376604 : Int) * (707621640739794887543231820886443268250426100625 : Int) = (3208095847138041122823622883554410258185591196 : Int) * 841202496869686477242025 * 7570822471827178295178225 := rfl
  have hBridge23 : ((q11EdgeS000G039082P08LogY ^ 2) * q11EdgeS000G039082P08LogH4) = N3.frac (3208095847138041122823622883554410258185591196) (707621640739794887543231820886443268250426100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (707621640739794887543231820886443268250426100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4953351485178564212802622746205102877752982704375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 707621640739794887543231820886443268250426100625 + (3208095847138041122823622883554410258185591196 : Int) * 7) * (4953351485178564212802622746205102877752982704375 : Int) = (730078311669761175402997181071324140057725238997 : Int) * 7 * 707621640739794887543231820886443268250426100625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082P08LogY ^ 2) * q11EdgeS000G039082P08LogH4)) = N3.frac (730078311669761175402997181071324140057725238997) (4953351485178564212802622746205102877752982704375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4953351485178564212802622746205102877752982704375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4953351485178564212802622746205102877752982704375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (730078311669761175402997181071324140057725238997 : Int) * 4953351485178564212802622746205102877752982704375 = (730078311669761175402997181071324140057725238997 : Int) * 4953351485178564212802622746205102877752982704375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082P08LogY ^ 2) * q11EdgeS000G039082P08LogH4)) = q11EdgeS000G039082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P08LogY ^ 2) 3 2 q11EdgeS000G039082P08LogH4 q11EdgeS000G039082P08LogH3 q11EdgeS000G039082P08LogH4_exact hBridge32
theorem q11EdgeS000G039082P08LogH2_exact : hsum (q11EdgeS000G039082P08LogY ^ 2) 2 4 = q11EdgeS000G039082P08LogH2 := by
  have hBridge1 : q11EdgeS000G039082P08LogY = N3.frac (-182340707571) (917170920205) := rfl
  have hInt2 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182340707571 : Int) * (-182340707571 : Int) * (841202496869686477242025 : Int) = (33248133637492936720041 : Int) * 917170920205 * 917170920205 := rfl
  have hBridge6 : (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) = N3.frac (33248133637492936720041) (841202496869686477242025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P08LogY ^ 2) = (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) := pow_two q11EdgeS000G039082P08LogY
  have hBridge8 : (q11EdgeS000G039082P08LogY ^ 2) = N3.frac (33248133637492936720041) (841202496869686477242025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P08LogH2 = N3.frac (857628068713307043618468516375366699116646967870665489501402139184910752) (4166771637205378025192339528805040344813327733690923348397991875901359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P08LogH3 = N3.frac (730078311669761175402997181071324140057725238997) (4953351485178564212802622746205102877752982704375) := rfl
  have hInt19 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4953351485178564212802622746205102877752982704375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4166771637205378025192339528805040344813327733690923348397991875901359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33248133637492936720041 : Int) * (730078311669761175402997181071324140057725238997 : Int) * (4166771637205378025192339528805040344813327733690923348397991875901359375 : Int) = (24273741272231438580000610614358630153981421132480819821803764004638877 : Int) * 841202496869686477242025 * 4953351485178564212802622746205102877752982704375 := rfl
  have hBridge23 : ((q11EdgeS000G039082P08LogY ^ 2) * q11EdgeS000G039082P08LogH3) = N3.frac (24273741272231438580000610614358630153981421132480819821803764004638877) (4166771637205378025192339528805040344813327733690923348397991875901359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4166771637205378025192339528805040344813327733690923348397991875901359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4166771637205378025192339528805040344813327733690923348397991875901359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4166771637205378025192339528805040344813327733690923348397991875901359375 + (24273741272231438580000610614358630153981421132480819821803764004638877 : Int) * 5) * (4166771637205378025192339528805040344813327733690923348397991875901359375 : Int) = (857628068713307043618468516375366699116646967870665489501402139184910752 : Int) * 5 * 4166771637205378025192339528805040344813327733690923348397991875901359375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082P08LogY ^ 2) * q11EdgeS000G039082P08LogH3)) = N3.frac (857628068713307043618468516375366699116646967870665489501402139184910752) (4166771637205378025192339528805040344813327733690923348397991875901359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4166771637205378025192339528805040344813327733690923348397991875901359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4166771637205378025192339528805040344813327733690923348397991875901359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (857628068713307043618468516375366699116646967870665489501402139184910752 : Int) * 4166771637205378025192339528805040344813327733690923348397991875901359375 = (857628068713307043618468516375366699116646967870665489501402139184910752 : Int) * 4166771637205378025192339528805040344813327733690923348397991875901359375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082P08LogY ^ 2) * q11EdgeS000G039082P08LogH3)) = q11EdgeS000G039082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P08LogY ^ 2) 2 3 q11EdgeS000G039082P08LogH3 q11EdgeS000G039082P08LogH2 q11EdgeS000G039082P08LogH3_exact hBridge32
theorem q11EdgeS000G039082P08LogH1_exact : hsum (q11EdgeS000G039082P08LogY ^ 2) 1 5 = q11EdgeS000G039082P08LogH1 := by
  have hBridge1 : q11EdgeS000G039082P08LogY = N3.frac (-182340707571) (917170920205) := rfl
  have hInt2 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182340707571 : Int) * (-182340707571 : Int) * (841202496869686477242025 : Int) = (33248133637492936720041 : Int) * 917170920205 * 917170920205 := rfl
  have hBridge6 : (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) = N3.frac (33248133637492936720041) (841202496869686477242025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P08LogY ^ 2) = (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) := pow_two q11EdgeS000G039082P08LogY
  have hBridge8 : (q11EdgeS000G039082P08LogY ^ 2) = N3.frac (33248133637492936720041) (841202496869686477242025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P08LogH1 = N3.frac (3590642303022490428829417730044568699952494110422673847276978943624161527348421965793568962076871) (10515296115308866218145431412162915392537430426288308366091702037663353883598895254359095133203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P08LogH2 = N3.frac (857628068713307043618468516375366699116646967870665489501402139184910752) (4166771637205378025192339528805040344813327733690923348397991875901359375) := rfl
  have hInt19 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4166771637205378025192339528805040344813327733690923348397991875901359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3505098705102955406048477137387638464179143475429436122030567345887784627866298418119698377734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33248133637492936720041 : Int) * (857628068713307043618468516375366699116646967870665489501402139184910752 : Int) * (3505098705102955406048477137387638464179143475429436122030567345887784627866298418119698377734375 : Int) = (28514532639845007593646864218976745257783544997745908415470532578792299827374515891290194780832 : Int) * 841202496869686477242025 * 4166771637205378025192339528805040344813327733690923348397991875901359375 := rfl
  have hBridge23 : ((q11EdgeS000G039082P08LogY ^ 2) * q11EdgeS000G039082P08LogH2) = N3.frac (28514532639845007593646864218976745257783544997745908415470532578792299827374515891290194780832) (3505098705102955406048477137387638464179143475429436122030567345887784627866298418119698377734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3505098705102955406048477137387638464179143475429436122030567345887784627866298418119698377734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10515296115308866218145431412162915392537430426288308366091702037663353883598895254359095133203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3505098705102955406048477137387638464179143475429436122030567345887784627866298418119698377734375 + (28514532639845007593646864218976745257783544997745908415470532578792299827374515891290194780832 : Int) * 3) * (10515296115308866218145431412162915392537430426288308366091702037663353883598895254359095133203125 : Int) = (3590642303022490428829417730044568699952494110422673847276978943624161527348421965793568962076871 : Int) * 3 * 3505098705102955406048477137387638464179143475429436122030567345887784627866298418119698377734375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082P08LogY ^ 2) * q11EdgeS000G039082P08LogH2)) = N3.frac (3590642303022490428829417730044568699952494110422673847276978943624161527348421965793568962076871) (10515296115308866218145431412162915392537430426288308366091702037663353883598895254359095133203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10515296115308866218145431412162915392537430426288308366091702037663353883598895254359095133203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10515296115308866218145431412162915392537430426288308366091702037663353883598895254359095133203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3590642303022490428829417730044568699952494110422673847276978943624161527348421965793568962076871 : Int) * 10515296115308866218145431412162915392537430426288308366091702037663353883598895254359095133203125 = (3590642303022490428829417730044568699952494110422673847276978943624161527348421965793568962076871 : Int) * 10515296115308866218145431412162915392537430426288308366091702037663353883598895254359095133203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082P08LogY ^ 2) * q11EdgeS000G039082P08LogH2)) = q11EdgeS000G039082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P08LogY ^ 2) 1 4 q11EdgeS000G039082P08LogH2 q11EdgeS000G039082P08LogH1 q11EdgeS000G039082P08LogH2_exact hBridge32
theorem q11EdgeS000G039082P08LogH0_exact : hsum (q11EdgeS000G039082P08LogY ^ 2) 0 6 = q11EdgeS000G039082P08LogH0 := by
  have hBridge1 : q11EdgeS000G039082P08LogY = N3.frac (-182340707571) (917170920205) := rfl
  have hInt2 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182340707571 : Int) * (-182340707571 : Int) * (841202496869686477242025 : Int) = (33248133637492936720041 : Int) * 917170920205 * 917170920205 := rfl
  have hBridge6 : (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) = N3.frac (33248133637492936720041) (841202496869686477242025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P08LogY ^ 2) = (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) := pow_two q11EdgeS000G039082P08LogY
  have hBridge8 : (q11EdgeS000G039082P08LogY ^ 2) = N3.frac (33248133637492936720041) (841202496869686477242025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P08LogH0 = N3.frac (2988291834219086693182567284119050916866681008114746045890873084826243589036754588839596986845148966565399615586719866612) (2948497782507310969771245188446363750591685041111249523041393402363015243662397295835430074961841396079843835418037109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P08LogH1 = N3.frac (3590642303022490428829417730044568699952494110422673847276978943624161527348421965793568962076871) (10515296115308866218145431412162915392537430426288308366091702037663353883598895254359095133203125) := rfl
  have hInt19 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10515296115308866218145431412162915392537430426288308366091702037663353883598895254359095133203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2948497782507310969771245188446363750591685041111249523041393402363015243662397295835430074961841396079843835418037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33248133637492936720041 : Int) * (3590642303022490428829417730044568699952494110422673847276978943624161527348421965793568962076871 : Int) * (2948497782507310969771245188446363750591685041111249523041393402363015243662397295835430074961841396079843835418037109375 : Int) = (39794051711775723411322095672687166274995967003496522849479682463228345374357293004166911883307570485555780168682757237 : Int) * 841202496869686477242025 * 10515296115308866218145431412162915392537430426288308366091702037663353883598895254359095133203125 := rfl
  have hBridge23 : ((q11EdgeS000G039082P08LogY ^ 2) * q11EdgeS000G039082P08LogH1) = N3.frac (39794051711775723411322095672687166274995967003496522849479682463228345374357293004166911883307570485555780168682757237) (2948497782507310969771245188446363750591685041111249523041393402363015243662397295835430074961841396079843835418037109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2948497782507310969771245188446363750591685041111249523041393402363015243662397295835430074961841396079843835418037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2948497782507310969771245188446363750591685041111249523041393402363015243662397295835430074961841396079843835418037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2948497782507310969771245188446363750591685041111249523041393402363015243662397295835430074961841396079843835418037109375 + (39794051711775723411322095672687166274995967003496522849479682463228345374357293004166911883307570485555780168682757237 : Int) * 1) * (2948497782507310969771245188446363750591685041111249523041393402363015243662397295835430074961841396079843835418037109375 : Int) = (2988291834219086693182567284119050916866681008114746045890873084826243589036754588839596986845148966565399615586719866612 : Int) * 1 * 2948497782507310969771245188446363750591685041111249523041393402363015243662397295835430074961841396079843835418037109375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082P08LogY ^ 2) * q11EdgeS000G039082P08LogH1)) = N3.frac (2988291834219086693182567284119050916866681008114746045890873084826243589036754588839596986845148966565399615586719866612) (2948497782507310969771245188446363750591685041111249523041393402363015243662397295835430074961841396079843835418037109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2948497782507310969771245188446363750591685041111249523041393402363015243662397295835430074961841396079843835418037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2948497782507310969771245188446363750591685041111249523041393402363015243662397295835430074961841396079843835418037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2988291834219086693182567284119050916866681008114746045890873084826243589036754588839596986845148966565399615586719866612 : Int) * 2948497782507310969771245188446363750591685041111249523041393402363015243662397295835430074961841396079843835418037109375 = (2988291834219086693182567284119050916866681008114746045890873084826243589036754588839596986845148966565399615586719866612 : Int) * 2948497782507310969771245188446363750591685041111249523041393402363015243662397295835430074961841396079843835418037109375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082P08LogY ^ 2) * q11EdgeS000G039082P08LogH1)) = q11EdgeS000G039082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P08LogY ^ 2) 0 5 q11EdgeS000G039082P08LogH1 q11EdgeS000G039082P08LogH0 q11EdgeS000G039082P08LogH1_exact hBridge32
theorem q11EdgeS000G039082P08LogP0_exact : (q11EdgeS000G039082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G039082P08LogP0 := by
  have hBridge1 : q11EdgeS000G039082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G039082P08LogP1_exact : (q11EdgeS000G039082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G039082P08LogP1 := by
  have hBridge1 : q11EdgeS000G039082P08LogP1 = N3.frac (33248133637492936720041) (841202496869686477242025) := rfl
  have hBridge2 : q11EdgeS000G039082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082P08LogY = N3.frac (-182340707571) (917170920205) := rfl
  have hInt4 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182340707571 : Int) * (-182340707571 : Int) * (841202496869686477242025 : Int) = (33248133637492936720041 : Int) * 917170920205 * 917170920205 := rfl
  have hBridge8 : (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) = N3.frac (33248133637492936720041) (841202496869686477242025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P08LogY ^ 2) = (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) := pow_two q11EdgeS000G039082P08LogY
  have hBridge10 : (q11EdgeS000G039082P08LogY ^ 2) = N3.frac (33248133637492936720041) (841202496869686477242025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33248133637492936720041 : Int) * (841202496869686477242025 : Int) = (33248133637492936720041 : Int) * 1 * 841202496869686477242025 := rfl
  have hBridge15 : (q11EdgeS000G039082P08LogP0 * (q11EdgeS000G039082P08LogY ^ 2)) = N3.frac (33248133637492936720041) (841202496869686477242025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33248133637492936720041 : Int) * 841202496869686477242025 = (33248133637492936720041 : Int) * 841202496869686477242025 := rfl
  have hBridge19 : (q11EdgeS000G039082P08LogP0 * (q11EdgeS000G039082P08LogY ^ 2)) = q11EdgeS000G039082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P08LogY ^ 2) 0 q11EdgeS000G039082P08LogP0 q11EdgeS000G039082P08LogP1 q11EdgeS000G039082P08LogP0_exact hBridge19
theorem q11EdgeS000G039082P08LogP2_exact : (q11EdgeS000G039082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G039082P08LogP2 := by
  have hBridge1 : q11EdgeS000G039082P08LogP2 = N3.frac (1105438390376589299654258234848198779211041681) (707621640739794887543231820886443268250426100625) := rfl
  have hBridge2 : q11EdgeS000G039082P08LogP1 = N3.frac (33248133637492936720041) (841202496869686477242025) := rfl
  have hBridge3 : q11EdgeS000G039082P08LogY = N3.frac (-182340707571) (917170920205) := rfl
  have hInt4 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182340707571 : Int) * (-182340707571 : Int) * (841202496869686477242025 : Int) = (33248133637492936720041 : Int) * 917170920205 * 917170920205 := rfl
  have hBridge8 : (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) = N3.frac (33248133637492936720041) (841202496869686477242025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P08LogY ^ 2) = (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) := pow_two q11EdgeS000G039082P08LogY
  have hBridge10 : (q11EdgeS000G039082P08LogY ^ 2) = N3.frac (33248133637492936720041) (841202496869686477242025) := hBridge9.trans hBridge8
  have hInt11 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (707621640739794887543231820886443268250426100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33248133637492936720041 : Int) * (33248133637492936720041 : Int) * (707621640739794887543231820886443268250426100625 : Int) = (1105438390376589299654258234848198779211041681 : Int) * 841202496869686477242025 * 841202496869686477242025 := rfl
  have hBridge15 : (q11EdgeS000G039082P08LogP1 * (q11EdgeS000G039082P08LogY ^ 2)) = N3.frac (1105438390376589299654258234848198779211041681) (707621640739794887543231820886443268250426100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (707621640739794887543231820886443268250426100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (707621640739794887543231820886443268250426100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1105438390376589299654258234848198779211041681 : Int) * 707621640739794887543231820886443268250426100625 = (1105438390376589299654258234848198779211041681 : Int) * 707621640739794887543231820886443268250426100625 := rfl
  have hBridge19 : (q11EdgeS000G039082P08LogP1 * (q11EdgeS000G039082P08LogY ^ 2)) = q11EdgeS000G039082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P08LogY ^ 2) 1 q11EdgeS000G039082P08LogP1 q11EdgeS000G039082P08LogP2 q11EdgeS000G039082P08LogP1_exact hBridge19
theorem q11EdgeS000G039082P08LogP3_exact : (q11EdgeS000G039082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G039082P08LogP3 := by
  have hBridge1 : q11EdgeS000G039082P08LogP3 = N3.frac (36753763331255926965528654156504750769553856627626195020963079028921) (595253091029339717884619932686434334973332533384417621199713125128765625) := rfl
  have hBridge2 : q11EdgeS000G039082P08LogP2 = N3.frac (1105438390376589299654258234848198779211041681) (707621640739794887543231820886443268250426100625) := rfl
  have hBridge3 : q11EdgeS000G039082P08LogY = N3.frac (-182340707571) (917170920205) := rfl
  have hInt4 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182340707571 : Int) * (-182340707571 : Int) * (841202496869686477242025 : Int) = (33248133637492936720041 : Int) * 917170920205 * 917170920205 := rfl
  have hBridge8 : (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) = N3.frac (33248133637492936720041) (841202496869686477242025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P08LogY ^ 2) = (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) := pow_two q11EdgeS000G039082P08LogY
  have hBridge10 : (q11EdgeS000G039082P08LogY ^ 2) = N3.frac (33248133637492936720041) (841202496869686477242025) := hBridge9.trans hBridge8
  have hInt11 : (707621640739794887543231820886443268250426100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595253091029339717884619932686434334973332533384417621199713125128765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1105438390376589299654258234848198779211041681 : Int) * (33248133637492936720041 : Int) * (595253091029339717884619932686434334973332533384417621199713125128765625 : Int) = (36753763331255926965528654156504750769553856627626195020963079028921 : Int) * 707621640739794887543231820886443268250426100625 * 841202496869686477242025 := rfl
  have hBridge15 : (q11EdgeS000G039082P08LogP2 * (q11EdgeS000G039082P08LogY ^ 2)) = N3.frac (36753763331255926965528654156504750769553856627626195020963079028921) (595253091029339717884619932686434334973332533384417621199713125128765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595253091029339717884619932686434334973332533384417621199713125128765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595253091029339717884619932686434334973332533384417621199713125128765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36753763331255926965528654156504750769553856627626195020963079028921 : Int) * 595253091029339717884619932686434334973332533384417621199713125128765625 = (36753763331255926965528654156504750769553856627626195020963079028921 : Int) * 595253091029339717884619932686434334973332533384417621199713125128765625 := rfl
  have hBridge19 : (q11EdgeS000G039082P08LogP2 * (q11EdgeS000G039082P08LogY ^ 2)) = q11EdgeS000G039082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P08LogY ^ 2) 2 q11EdgeS000G039082P08LogP2 q11EdgeS000G039082P08LogP3 q11EdgeS000G039082P08LogP2_exact hBridge19
theorem q11EdgeS000G039082P08LogP4_exact : (q11EdgeS000G039082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G039082P08LogP4 := by
  have hBridge1 : q11EdgeS000G039082P08LogP4 = N3.frac (1221994034918384638343881060163754207263013709353231926869728494078004141329153589119305761) (500728386443279343721211019626805494882734782204205160290081049412540661123756916874242625390625) := rfl
  have hBridge2 : q11EdgeS000G039082P08LogP3 = N3.frac (36753763331255926965528654156504750769553856627626195020963079028921) (595253091029339717884619932686434334973332533384417621199713125128765625) := rfl
  have hBridge3 : q11EdgeS000G039082P08LogY = N3.frac (-182340707571) (917170920205) := rfl
  have hInt4 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182340707571 : Int) * (-182340707571 : Int) * (841202496869686477242025 : Int) = (33248133637492936720041 : Int) * 917170920205 * 917170920205 := rfl
  have hBridge8 : (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) = N3.frac (33248133637492936720041) (841202496869686477242025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P08LogY ^ 2) = (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) := pow_two q11EdgeS000G039082P08LogY
  have hBridge10 : (q11EdgeS000G039082P08LogY ^ 2) = N3.frac (33248133637492936720041) (841202496869686477242025) := hBridge9.trans hBridge8
  have hInt11 : (595253091029339717884619932686434334973332533384417621199713125128765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (500728386443279343721211019626805494882734782204205160290081049412540661123756916874242625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36753763331255926965528654156504750769553856627626195020963079028921 : Int) * (33248133637492936720041 : Int) * (500728386443279343721211019626805494882734782204205160290081049412540661123756916874242625390625 : Int) = (1221994034918384638343881060163754207263013709353231926869728494078004141329153589119305761 : Int) * 595253091029339717884619932686434334973332533384417621199713125128765625 * 841202496869686477242025 := rfl
  have hBridge15 : (q11EdgeS000G039082P08LogP3 * (q11EdgeS000G039082P08LogY ^ 2)) = N3.frac (1221994034918384638343881060163754207263013709353231926869728494078004141329153589119305761) (500728386443279343721211019626805494882734782204205160290081049412540661123756916874242625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (500728386443279343721211019626805494882734782204205160290081049412540661123756916874242625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500728386443279343721211019626805494882734782204205160290081049412540661123756916874242625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1221994034918384638343881060163754207263013709353231926869728494078004141329153589119305761 : Int) * 500728386443279343721211019626805494882734782204205160290081049412540661123756916874242625390625 = (1221994034918384638343881060163754207263013709353231926869728494078004141329153589119305761 : Int) * 500728386443279343721211019626805494882734782204205160290081049412540661123756916874242625390625 := rfl
  have hBridge19 : (q11EdgeS000G039082P08LogP3 * (q11EdgeS000G039082P08LogY ^ 2)) = q11EdgeS000G039082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P08LogY ^ 2) 3 q11EdgeS000G039082P08LogP3 q11EdgeS000G039082P08LogP4 q11EdgeS000G039082P08LogP3_exact hBridge19
theorem q11EdgeS000G039082P08LogP5_exact : (q11EdgeS000G039082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G039082P08LogP5 := by
  have hBridge1 : q11EdgeS000G039082P08LogP5 = N3.frac (40629020977185662575307607596313009718741018601220476020121143090526171133314142988967274658783176324658335456201) (421213968929615852824463598349480535798812148730178503291627628909002177666056756547918582137405913725691976488291015625) := rfl
  have hBridge2 : q11EdgeS000G039082P08LogP4 = N3.frac (1221994034918384638343881060163754207263013709353231926869728494078004141329153589119305761) (500728386443279343721211019626805494882734782204205160290081049412540661123756916874242625390625) := rfl
  have hBridge3 : q11EdgeS000G039082P08LogY = N3.frac (-182340707571) (917170920205) := rfl
  have hInt4 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182340707571 : Int) * (-182340707571 : Int) * (841202496869686477242025 : Int) = (33248133637492936720041 : Int) * 917170920205 * 917170920205 := rfl
  have hBridge8 : (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) = N3.frac (33248133637492936720041) (841202496869686477242025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P08LogY ^ 2) = (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) := pow_two q11EdgeS000G039082P08LogY
  have hBridge10 : (q11EdgeS000G039082P08LogY ^ 2) = N3.frac (33248133637492936720041) (841202496869686477242025) := hBridge9.trans hBridge8
  have hInt11 : (500728386443279343721211019626805494882734782204205160290081049412540661123756916874242625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (421213968929615852824463598349480535798812148730178503291627628909002177666056756547918582137405913725691976488291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1221994034918384638343881060163754207263013709353231926869728494078004141329153589119305761 : Int) * (33248133637492936720041 : Int) * (421213968929615852824463598349480535798812148730178503291627628909002177666056756547918582137405913725691976488291015625 : Int) = (40629020977185662575307607596313009718741018601220476020121143090526171133314142988967274658783176324658335456201 : Int) * 500728386443279343721211019626805494882734782204205160290081049412540661123756916874242625390625 * 841202496869686477242025 := rfl
  have hBridge15 : (q11EdgeS000G039082P08LogP4 * (q11EdgeS000G039082P08LogY ^ 2)) = N3.frac (40629020977185662575307607596313009718741018601220476020121143090526171133314142988967274658783176324658335456201) (421213968929615852824463598349480535798812148730178503291627628909002177666056756547918582137405913725691976488291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (421213968929615852824463598349480535798812148730178503291627628909002177666056756547918582137405913725691976488291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (421213968929615852824463598349480535798812148730178503291627628909002177666056756547918582137405913725691976488291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40629020977185662575307607596313009718741018601220476020121143090526171133314142988967274658783176324658335456201 : Int) * 421213968929615852824463598349480535798812148730178503291627628909002177666056756547918582137405913725691976488291015625 = (40629020977185662575307607596313009718741018601220476020121143090526171133314142988967274658783176324658335456201 : Int) * 421213968929615852824463598349480535798812148730178503291627628909002177666056756547918582137405913725691976488291015625 := rfl
  have hBridge19 : (q11EdgeS000G039082P08LogP4 * (q11EdgeS000G039082P08LogY ^ 2)) = q11EdgeS000G039082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P08LogY ^ 2) 4 q11EdgeS000G039082P08LogP4 q11EdgeS000G039082P08LogP5 q11EdgeS000G039082P08LogP4_exact hBridge19
theorem q11EdgeS000G039082P08LogP6_exact : (q11EdgeS000G039082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G039082P08LogP6 := by
  have hBridge1 : q11EdgeS000G039082P08LogP6 = N3.frac (1350839119009972773803187798945934792855542400862414351654954657611860536280879969538636693865965026669762192003415053562787416354424241) (354326242379983396520636811629173030060521677696423732585117853746064377163012032452195690032600249476638423817992382806854245739236836181640625) := rfl
  have hBridge2 : q11EdgeS000G039082P08LogP5 = N3.frac (40629020977185662575307607596313009718741018601220476020121143090526171133314142988967274658783176324658335456201) (421213968929615852824463598349480535798812148730178503291627628909002177666056756547918582137405913725691976488291015625) := rfl
  have hBridge3 : q11EdgeS000G039082P08LogY = N3.frac (-182340707571) (917170920205) := rfl
  have hInt4 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182340707571 : Int) * (-182340707571 : Int) * (841202496869686477242025 : Int) = (33248133637492936720041 : Int) * 917170920205 * 917170920205 := rfl
  have hBridge8 : (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) = N3.frac (33248133637492936720041) (841202496869686477242025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P08LogY ^ 2) = (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) := pow_two q11EdgeS000G039082P08LogY
  have hBridge10 : (q11EdgeS000G039082P08LogY ^ 2) = N3.frac (33248133637492936720041) (841202496869686477242025) := hBridge9.trans hBridge8
  have hInt11 : (421213968929615852824463598349480535798812148730178503291627628909002177666056756547918582137405913725691976488291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (354326242379983396520636811629173030060521677696423732585117853746064377163012032452195690032600249476638423817992382806854245739236836181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40629020977185662575307607596313009718741018601220476020121143090526171133314142988967274658783176324658335456201 : Int) * (33248133637492936720041 : Int) * (354326242379983396520636811629173030060521677696423732585117853746064377163012032452195690032600249476638423817992382806854245739236836181640625 : Int) = (1350839119009972773803187798945934792855542400862414351654954657611860536280879969538636693865965026669762192003415053562787416354424241 : Int) * 421213968929615852824463598349480535798812148730178503291627628909002177666056756547918582137405913725691976488291015625 * 841202496869686477242025 := rfl
  have hBridge15 : (q11EdgeS000G039082P08LogP5 * (q11EdgeS000G039082P08LogY ^ 2)) = N3.frac (1350839119009972773803187798945934792855542400862414351654954657611860536280879969538636693865965026669762192003415053562787416354424241) (354326242379983396520636811629173030060521677696423732585117853746064377163012032452195690032600249476638423817992382806854245739236836181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (354326242379983396520636811629173030060521677696423732585117853746064377163012032452195690032600249476638423817992382806854245739236836181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (354326242379983396520636811629173030060521677696423732585117853746064377163012032452195690032600249476638423817992382806854245739236836181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1350839119009972773803187798945934792855542400862414351654954657611860536280879969538636693865965026669762192003415053562787416354424241 : Int) * 354326242379983396520636811629173030060521677696423732585117853746064377163012032452195690032600249476638423817992382806854245739236836181640625 = (1350839119009972773803187798945934792855542400862414351654954657611860536280879969538636693865965026669762192003415053562787416354424241 : Int) * 354326242379983396520636811629173030060521677696423732585117853746064377163012032452195690032600249476638423817992382806854245739236836181640625 := rfl
  have hBridge19 : (q11EdgeS000G039082P08LogP5 * (q11EdgeS000G039082P08LogY ^ 2)) = q11EdgeS000G039082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P08LogY ^ 2) 5 q11EdgeS000G039082P08LogP5 q11EdgeS000G039082P08LogP6 q11EdgeS000G039082P08LogP5_exact hBridge19
def q11EdgeS000G039082P08LogPositive : QI := ⟨((39880010075 : Rat) / 137438953472), ((319040084073 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G039082P08LogPositive_exact : logPos q11EdgeS000G039082P08LogArgument q11EdgeS000G039082P08LogK = q11EdgeS000G039082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G039082P08LogArgument q11EdgeS000G039082P08LogK q11EdgeS000G039082P08LogDown q11EdgeS000G039082P08LogUp q11EdgeS000G039082P08LogY q11EdgeS000G039082P08LogH0 q11EdgeS000G039082P08LogP6 q11EdgeS000G039082P08LogPositive
    q11EdgeS000G039082P08LogDown_exact q11EdgeS000G039082P08LogUp_exact q11EdgeS000G039082P08LogY_exact q11EdgeS000G039082P08LogH0_exact q11EdgeS000G039082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P08LogDown = N3.frac (367415106317) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G039082P08LogUp = N3.frac (734830212635) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G039082P08LogY = N3.frac (-182340707571) (917170920205) := rfl
  have hBridge7 : q11EdgeS000G039082P08LogH0 = N3.frac (2988291834219086693182567284119050916866681008114746045890873084826243589036754588839596986845148966565399615586719866612) (2948497782507310969771245188446363750591685041111249523041393402363015243662397295835430074961841396079843835418037109375) := rfl
  have hBridge8 : q11EdgeS000G039082P08LogP6 = N3.frac (1350839119009972773803187798945934792855542400862414351654954657611860536280879969538636693865965026669762192003415053562787416354424241) (354326242379983396520636811629173030060521677696423732585117853746064377163012032452195690032600249476638423817992382806854245739236836181640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (367415106317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367415106316 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G039082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (917170920205 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 917170920204 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182340707571 : Int) * 1 < (0 : Int) * 917170920205 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182340707570 rfl
  have hBridge16 : q11EdgeS000G039082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G039082P08LogY) = N3.frac (182340707571) (917170920205) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182340707571) (917170920205))
  have hInt18 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2948497782507310969771245188446363750591685041111249523041393402363015243662397295835430074961841396079843835418037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2704276424404632354285183887836030075416330882377537980825242137150702512488283222177685016094684203503812250183057666460306982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182340707571 : Int) * (2988291834219086693182567284119050916866681008114746045890873084826243589036754588839596986845148966565399615586719866612 : Int) * (2704276424404632354285183887836030075416330882377537980825242137150702512488283222177685016094684203503812250183057666460306982421875 : Int) = (-544887247480149697868299900468583535582446913293990386766716235338176759614964370054493294403824041572434387552453900788994818519452 : Int) * 917170920205 * 2948497782507310969771245188446363750591685041111249523041393402363015243662397295835430074961841396079843835418037109375 := rfl
  have hBridge22 : (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogH0) = N3.frac (-544887247480149697868299900468583535582446913293990386766716235338176759614964370054493294403824041572434387552453900788994818519452) (2704276424404632354285183887836030075416330882377537980825242137150702512488283222177685016094684203503812250183057666460306982421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2704276424404632354285183887836030075416330882377537980825242137150702512488283222177685016094684203503812250183057666460306982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2704276424404632354285183887836030075416330882377537980825242137150702512488283222177685016094684203503812250183057666460306982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-544887247480149697868299900468583535582446913293990386766716235338176759614964370054493294403824041572434387552453900788994818519452 : Int) * (2704276424404632354285183887836030075416330882377537980825242137150702512488283222177685016094684203503812250183057666460306982421875 : Int) = (-1089774494960299395736599800937167071164893826587980773533432470676353519229928740108986588807648083144868775104907801577989637038904 : Int) * 1 * 2704276424404632354285183887836030075416330882377537980825242137150702512488283222177685016094684203503812250183057666460306982421875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogH0)) = N3.frac (-1089774494960299395736599800937167071164893826587980773533432470676353519229928740108986588807648083144868775104907801577989637038904) (2704276424404632354285183887836030075416330882377537980825242137150702512488283222177685016094684203503812250183057666460306982421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (354326242379983396520636811629173030060521677696423732585117853746064377163012032452195690032600249476638423817992382806854245739236836181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (324977725776429241059453859794525873203776793975179379452693385408652471199769933093667643699934917261401032823208863174643129345967049515148170557861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182340707571 : Int) * (1350839119009972773803187798945934792855542400862414351654954657611860536280879969538636693865965026669762192003415053562787416354424241 : Int) * (324977725776429241059453859794525873203776793975179379452693385408652471199769933093667643699934917261401032823208863174643129345967049515148170557861328125 : Int) = (246312960774864712580718795955195838103306916962244753500149647116868691267227170444195941182224178397704323840206658915031521973120693420254628611 : Int) * 917170920205 * 354326242379983396520636811629173030060521677696423732585117853746064377163012032452195690032600249476638423817992382806854245739236836181640625 := rfl
  have hBridge32 : ((-q11EdgeS000G039082P08LogY) * q11EdgeS000G039082P08LogP6) = N3.frac (246312960774864712580718795955195838103306916962244753500149647116868691267227170444195941182224178397704323840206658915031521973120693420254628611) (324977725776429241059453859794525873203776793975179379452693385408652471199769933093667643699934917261401032823208863174643129345967049515148170557861328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (917170920205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182340707571 : Int) * (-182340707571 : Int) * (841202496869686477242025 : Int) = (33248133637492936720041 : Int) * 917170920205 * 917170920205 := rfl
  have hBridge37 : (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) = N3.frac (33248133637492936720041) (841202496869686477242025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G039082P08LogY ^ 2) = (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogY) := pow_two q11EdgeS000G039082P08LogY
  have hBridge39 : (q11EdgeS000G039082P08LogY ^ 2) = N3.frac (33248133637492936720041) (841202496869686477242025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 841202496869686477242025 - (33248133637492936720041 : Int) * 1) * (841202496869686477242025 : Int) = (807954363232193540521984 : Int) * 1 * 841202496869686477242025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G039082P08LogY ^ 2)) = N3.frac (807954363232193540521984) (841202496869686477242025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (324977725776429241059453859794525873203776793975179379452693385408652471199769933093667643699934917261401032823208863174643129345967049515148170557861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (841202496869686477242025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (312133133783382557941188438898694537045521681019165541297520992114510908863605819616882851450307506523609061500435314206329647709461333370784972800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (807954363232193540521984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (246312960774864712580718795955195838103306916962244753500149647116868691267227170444195941182224178397704323840206658915031521973120693420254628611 : Int) * 841202496869686477242025 * (312133133783382557941188438898694537045521681019165541297520992114510908863605819616882851450307506523609061500435314206329647709461333370784972800000000000 : Int) = (246312960774864712580718795955195838103306916962244753500149647116868691267227170444195941182224178397704323840206658915031521973120693420254628611 : Int) * 324977725776429241059453859794525873203776793975179379452693385408652471199769933093667643699934917261401032823208863174643129345967049515148170557861328125 * (807954363232193540521984 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G039082P08LogY) * q11EdgeS000G039082P08LogP6) / ((1 : Rat) - (q11EdgeS000G039082P08LogY ^ 2))) = N3.frac (246312960774864712580718795955195838103306916962244753500149647116868691267227170444195941182224178397704323840206658915031521973120693420254628611) (312133133783382557941188438898694537045521681019165541297520992114510908863605819616882851450307506523609061500435314206329647709461333370784972800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (312133133783382557941188438898694537045521681019165541297520992114510908863605819616882851450307506523609061500435314206329647709461333370784972800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (156066566891691278970594219449347268522760840509582770648760496057255454431802909808441425725153753261804530750217657103164823854730666685392486400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (246312960774864712580718795955195838103306916962244753500149647116868691267227170444195941182224178397704323840206658915031521973120693420254628611 : Int) * (156066566891691278970594219449347268522760840509582770648760496057255454431802909808441425725153753261804530750217657103164823854730666685392486400000000000 : Int) = (246312960774864712580718795955195838103306916962244753500149647116868691267227170444195941182224178397704323840206658915031521973120693420254628611 : Int) * 1 * 312133133783382557941188438898694537045521681019165541297520992114510908863605819616882851450307506523609061500435314206329647709461333370784972800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G039082P08LogY) * q11EdgeS000G039082P08LogP6) / ((1 : Rat) - (q11EdgeS000G039082P08LogY ^ 2)))) = N3.frac (246312960774864712580718795955195838103306916962244753500149647116868691267227170444195941182224178397704323840206658915031521973120693420254628611) (156066566891691278970594219449347268522760840509582770648760496057255454431802909808441425725153753261804530750217657103164823854730666685392486400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G039082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G039082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G039082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G039082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734830212635 : Int) * 549755813888 - (367415106317 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G039082P08LogUp - q11EdgeS000G039082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734830212634 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (367415106317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (734830212634 : Int) = (1 : Int) * 1099511627776 * (367415106317 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G039082P08LogUp - q11EdgeS000G039082P08LogDown) / q11EdgeS000G039082P08LogDown) = N3.frac (1) (734830212634) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2704276424404632354285183887836030075416330882377537980825242137150702512488283222177685016094684203503812250183057666460306982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (156066566891691278970594219449347268522760840509582770648760496057255454431802909808441425725153753261804530750217657103164823854730666685392486400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (31213313378338255794118843889869453704552168101916554129752099211451090886360581961688285145030750652360906150043531420632964770946133337078497280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1089774494960299395736599800937167071164893826587980773533432470676353519229928740108986588807648083144868775104907801577989637038904 : Int) * 156066566891691278970594219449347268522760840509582770648760496057255454431802909808441425725153753261804530750217657103164823854730666685392486400000000000 - (246312960774864712580718795955195838103306916962244753500149647116868691267227170444195941182224178397704323840206658915031521973120693420254628611 : Int) * 2704276424404632354285183887836030075416330882377537980825242137150702512488283222177685016094684203503812250183057666460306982421875) * (31213313378338255794118843889869453704552168101916554129752099211451090886360581961688285145030750652360906150043531420632964770946133337078497280000000000 : Int) = (-12578400879867363682502061574506824321534552048391659208606050806961299946253584802661573423567573120592048979258990935999026190731162699544361258054858087 : Int) * 2704276424404632354285183887836030075416330882377537980825242137150702512488283222177685016094684203503812250183057666460306982421875 * 156066566891691278970594219449347268522760840509582770648760496057255454431802909808441425725153753261804530750217657103164823854730666685392486400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P08LogY) * q11EdgeS000G039082P08LogP6) / ((1 : Rat) - (q11EdgeS000G039082P08LogY ^ 2))))) = N3.frac (-12578400879867363682502061574506824321534552048391659208606050806961299946253584802661573423567573120592048979258990935999026190731162699544361258054858087) (31213313378338255794118843889869453704552168101916554129752099211451090886360581961688285145030750652360906150043531420632964770946133337078497280000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G039082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (31213313378338255794118843889869453704552168101916554129752099211451090886360581961688285145030750652360906150043531420632964770946133337078497280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1524087567301672646197209174310031919167586333101394244616801719309135297185575291098060798097204621697309870607594307648093982956354166849536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12578400879867363682502061574506824321534552048391659208606050806961299946253584802661573423567573120592048979258990935999026190731162699544361258054858087 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 31213313378338255794118843889869453704552168101916554129752099211451090886360581961688285145030750652360906150043531420632964770946133337078497280000000000) * (1524087567301672646197209174310031919167586333101394244616801719309135297185575291098060798097204621697309870607594307648093982956354166849536000000000000000000000 : Int) = (442237269739346671136400189381952498666973025423338552294669597335679480859971476717133511490044842412765715571501071347398954327889774981107506517820812073583637 : Int) * 31213313378338255794118843889869453704552168101916554129752099211451090886360581961688285145030750652360906150043531420632964770946133337078497280000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P08LogY) * q11EdgeS000G039082P08LogP6) / ((1 : Rat) - (q11EdgeS000G039082P08LogY ^ 2))))) + ((q11EdgeS000G039082P08LogK : Rat) * L2.lo)) = N3.frac (442237269739346671136400189381952498666973025423338552294669597335679480859971476717133511490044842412765715571501071347398954327889774981107506517820812073583637) (1524087567301672646197209174310031919167586333101394244616801719309135297185575291098060798097204621697309870607594307648093982956354166849536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2704276424404632354285183887836030075416330882377537980825242137150702512488283222177685016094684203503812250183057666460306982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (156066566891691278970594219449347268522760840509582770648760496057255454431802909808441425725153753261804530750217657103164823854730666685392486400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (156066566891691278970594219449347268522760840509582770648760496057255454431802909808441425725153753261804530750217657103164823854730666685392486400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1089774494960299395736599800937167071164893826587980773533432470676353519229928740108986588807648083144868775104907801577989637038904 : Int) * 156066566891691278970594219449347268522760840509582770648760496057255454431802909808441425725153753261804530750217657103164823854730666685392486400000000000 + (246312960774864712580718795955195838103306916962244753500149647116868691267227170444195941182224178397704323840206658915031521973120693420254628611 : Int) * 2704276424404632354285183887836030075416330882377537980825242137150702512488283222177685016094684203503812250183057666460306982421875) * (156066566891691278970594219449347268522760840509582770648760496057255454431802909808441425725153753261804530750217657103164823854730666685392486400000000000 : Int) = (-62892003906710896862780882711096529697281084035344462118540747034507205497530541478853526229445983238511888100886306999581813123592769551480419449765033213 : Int) * 2704276424404632354285183887836030075416330882377537980825242137150702512488283222177685016094684203503812250183057666460306982421875 * 156066566891691278970594219449347268522760840509582770648760496057255454431802909808441425725153753261804530750217657103164823854730666685392486400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P08LogY) * q11EdgeS000G039082P08LogP6) / ((1 : Rat) - (q11EdgeS000G039082P08LogY ^ 2))))) = N3.frac (-62892003906710896862780882711096529697281084035344462118540747034507205497530541478853526229445983238511888100886306999581813123592769551480419449765033213) (156066566891691278970594219449347268522760840509582770648760496057255454431802909808441425725153753261804530750217657103164823854730666685392486400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (156066566891691278970594219449347268522760840509582770648760496057255454431802909808441425725153753261804530750217657103164823854730666685392486400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734830212634 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (156066566891691278970594219449347268522760840509582770648760496057255454431802909808441425725153753261804530750217657103164823854730666685392486400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-62892003906710896862780882711096529697281084035344462118540747034507205497530541478853526229445983238511888100886306999581813123592769551480419449765033213 : Int) * 734830212634 + (1 : Int) * 156066566891691278970594219449347268522760840509582770648760496057255454431802909808441425725153753261804530750217657103164823854730666685392486400000000000) * (156066566891691278970594219449347268522760840509582770648760496057255454431802909808441425725153753261804530750217657103164823854730666685392486400000000000 : Int) = (-62892003906498512336112782830272605578321506775744269117871008093201746479101404767272960139892819187401197316090939096023222902962294679313609849765033213 : Int) * 156066566891691278970594219449347268522760840509582770648760496057255454431802909808441425725153753261804530750217657103164823854730666685392486400000000000 * 734830212634 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P08LogY) * q11EdgeS000G039082P08LogP6) / ((1 : Rat) - (q11EdgeS000G039082P08LogY ^ 2))))) + ((q11EdgeS000G039082P08LogUp - q11EdgeS000G039082P08LogDown) / q11EdgeS000G039082P08LogDown)) = N3.frac (-62892003906498512336112782830272605578321506775744269117871008093201746479101404767272960139892819187401197316090939096023222902962294679313609849765033213) (156066566891691278970594219449347268522760840509582770648760496057255454431802909808441425725153753261804530750217657103164823854730666685392486400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G039082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (156066566891691278970594219449347268522760840509582770648760496057255454431802909808441425725153753261804530750217657103164823854730666685392486400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1524087567301672646197209174310031919167586333101394244616801719309135297185575291098060798097204621697309870607594307648093982956354166849536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-62892003906498512336112782830272605578321506775744269117871008093201746479101404767272960139892819187401197316090939096023222902962294679313609849765033213 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 156066566891691278970594219449347268522760840509582770648760496057255454431802909808441425725153753261804530750217657103164823854730666685392486400000000000) * (1524087567301672646197209174310031919167586333101394244616801719309135297185575291098060798097204621697309870607594307648093982956354166849536000000000000000000000 : Int) = (442237274552220753915243857440089288787303569228644940904845444817264793582776942948502285243725011605807600395028115656321928756051263999773143865125381299026923 : Int) * 156066566891691278970594219449347268522760840509582770648760496057255454431802909808441425725153753261804530750217657103164823854730666685392486400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P08LogY) * q11EdgeS000G039082P08LogP6) / ((1 : Rat) - (q11EdgeS000G039082P08LogY ^ 2))))) + ((q11EdgeS000G039082P08LogUp - q11EdgeS000G039082P08LogDown) / q11EdgeS000G039082P08LogDown)) + ((q11EdgeS000G039082P08LogK : Rat) * L2.hi)) = N3.frac (442237274552220753915243857440089288787303569228644940904845444817264793582776942948502285243725011605807600395028115656321928756051263999773143865125381299026923) (1524087567301672646197209174310031919167586333101394244616801719309135297185575291098060798097204621697309870607594307648093982956354166849536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1524087567301672646197209174310031919167586333101394244616801719309135297185575291098060798097204621697309870607594307648093982956354166849536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319040080600 : Int) * 1524087567301672646197209174310031919167586333101394244616801719309135297185575291098060798097204621697309870607594307648093982956354166849536000000000000000000000 ≤ (442237269739346671136400189381952498666973025423338552294669597335679480859971476717133511490044842412765715571501071347398954327889774981107506517820812073583637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 939480058377429485373230326634552693771135358926932332046317152958980656892172398505514759491185288324114188757437097968106850762060626060090635316138607548301312 rfl
  have hInt115 : (442237269739346671136400189381952498666973025423338552294669597335679480859971476717133511490044842412765715571501071347398954327889774981107506517820812073583637 : Int) * 1099511627776 < ((319040080600 : Int)+1) * 1524087567301672646197209174310031919167586333101394244616801719309135297185575291098060798097204621697309870607594307648093982956354166849536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584607508924243160823978847675479225396450974174461912570484566350154640293402892592546038606019333373195681850157209679987132194293540789445364683861392451698687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P08LogY) * q11EdgeS000G039082P08LogP6) / ((1 : Rat) - (q11EdgeS000G039082P08LogY ^ 2))))) + ((q11EdgeS000G039082P08LogK : Rat) * L2.lo))) = N3.frac (319040080600) 1099511627776 := root129_rdn_cert (319040080600 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1524087567301672646197209174310031919167586333101394244616801719309135297185575291098060798097204621697309870607594307648093982956354166849536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319040084073 : Int)-1) * 1524087567301672646197209174310031919167586333101394244616801719309135297185575291098060798097204621697309870607594307648093982956354166849536000000000000000000000 < (442237274552220753915243857440089288787303569228644940904845444817264793582776942948502285243725011605807600395028115656321928756051263999773143865125381299026923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1118463424059372770295576229080040474455087398072587404588925088507069682017642368484372265929309910527574428851977558697259592209397091682444190425761512578613247 rfl
  have hInt119 : (442237274552220753915243857440089288787303569228644940904845444817264793582776942948502285243725011605807600395028115656321928756051263999773143865125381299026923 : Int) * 1099511627776 ≤ (319040084073 : Int) * 1524087567301672646197209174310031919167586333101394244616801719309135297185575291098060798097204621697309870607594307648093982956354166849536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 405624143242299875901632945229991444712498935028806840027876630802065615167932922613688532167894711169735441755616748950834390746957075167091809574238487421386752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P08LogY) * q11EdgeS000G039082P08LogP6) / ((1 : Rat) - (q11EdgeS000G039082P08LogY ^ 2))))) + ((q11EdgeS000G039082P08LogUp - q11EdgeS000G039082P08LogDown) / q11EdgeS000G039082P08LogDown)) + ((q11EdgeS000G039082P08LogK : Rat) * L2.hi))) = N3.frac (319040084073) 1099511627776 := root129_rup_cert (319040084073 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G039082P08LogPositive.lo = N3.frac (39880010075) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G039082P08LogPositive.hi = N3.frac (319040084073) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319040080600 : Int) * 137438953472 = (39880010075 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P08LogY) * q11EdgeS000G039082P08LogP6) / ((1 : Rat) - (q11EdgeS000G039082P08LogY ^ 2))))) + ((q11EdgeS000G039082P08LogK : Rat) * L2.lo))) = q11EdgeS000G039082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319040084073 : Int) * 1099511627776 = (319040084073 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G039082P08LogY * q11EdgeS000G039082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P08LogY) * q11EdgeS000G039082P08LogP6) / ((1 : Rat) - (q11EdgeS000G039082P08LogY ^ 2))))) + ((q11EdgeS000G039082P08LogUp - q11EdgeS000G039082P08LogDown) / q11EdgeS000G039082P08LogDown)) + ((q11EdgeS000G039082P08LogK : Rat) * L2.hi))) = q11EdgeS000G039082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G039082P08LogValue : QI := ⟨((39880010075 : Rat) / 137438953472), ((319040084073 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G039082P08LogValue_exact : logI q11EdgeS000G039082P08LogArgument = q11EdgeS000G039082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G039082P08LogArgument q11EdgeS000G039082P08LogK q11EdgeS000G039082P08LogPositive q11EdgeS000G039082P08LogValue q11EdgeS000G039082P08LogK_exact q11EdgeS000G039082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P08LogArgument = N3.frac (33477617459869606764445025988197215081447601) (25045941929481746637651382504050840025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25045941929481746637651382504050840025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25045941929481746637651382504050840024999999 rfl
  have hInt7 : (0 : Int) * 25045941929481746637651382504050840025000000 < (33477617459869606764445025988197215081447601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33477617459869606764445025988197215081447600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G039082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082P08LogPositive.lo = N3.frac (39880010075) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G039082P08LogPositive.hi = N3.frac (319040084073) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G039082P08LogValue.lo = N3.frac (39880010075) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G039082P08LogValue.hi = N3.frac (319040084073) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (39880010075 : Int) * 137438953472 = (39880010075 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G039082P08LogPositive.lo = q11EdgeS000G039082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319040084073 : Int) * 1099511627776 = (319040084073 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G039082P08LogPositive.hi = q11EdgeS000G039082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G039082P08AtanMagnitude : Rat := ((5775570163668963972551 : Rat) / 346996749850000000000)
def q11EdgeS000G039082P08AtanReduced : Rat := ((346996749850000000000 : Rat) / 5775570163668963972551)
def q11EdgeS000G039082P08AtanRatio : Rat := ((346996749850000000000 : Rat) / 5775570163668963972551)
def q11EdgeS000G039082P08AtanDown : Rat := ((4128672045 : Rat) / 68719476736)
def q11EdgeS000G039082P08AtanUp : Rat := ((66058752721 : Rat) / 1099511627776)
def q11EdgeS000G039082P08AtanIndex : Nat := 0
theorem q11EdgeS000G039082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G039082P08AtanArgument = q11EdgeS000G039082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G039082P08AtanArgument = N3.frac (5775570163668963972551) (346996749850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (0 : Int) * 346996749850000000000 ≤ (5775570163668963972551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5775570163668963972551 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G039082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G039082P08AtanMagnitude = N3.frac (5775570163668963972551) (346996749850000000000) := rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5775570163668963972551 : Int) * 346996749850000000000 = (5775570163668963972551 : Int) * 346996749850000000000 := rfl
  have hBridge11 : q11EdgeS000G039082P08AtanArgument = q11EdgeS000G039082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G039082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G039082P08AtanMagnitude = q11EdgeS000G039082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G039082P08AtanMagnitude = N3.frac (5775570163668963972551) (346996749850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (1 : Int) * 346996749850000000000 < (5775570163668963972551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5428573413818963972550 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G039082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5775570163668963972551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5775570163668963972551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 346996749850000000000 * (5775570163668963972551 : Int) = (346996749850000000000 : Int) * 1 * (5775570163668963972551 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G039082P08AtanMagnitude) = N3.frac (346996749850000000000) (5775570163668963972551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G039082P08AtanReduced = N3.frac (346996749850000000000) (5775570163668963972551) := rfl
  have hInt14 : (5775570163668963972551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5775570163668963972551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (346996749850000000000 : Int) * 5775570163668963972551 = (346996749850000000000 : Int) * 5775570163668963972551 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G039082P08AtanMagnitude) = q11EdgeS000G039082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G039082P08AtanIndex_exact : atIdx q11EdgeS000G039082P08AtanReduced = q11EdgeS000G039082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G039082P08AtanReduced = N3.frac (346996749850000000000) (5775570163668963972551) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5775570163668963972551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5775570163668963972550 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (346996749850000000000 : Int) * 8 < (1 : Int) * 5775570163668963972551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2999596164868963972550 rfl
  have hBridge13 : q11EdgeS000G039082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G039082P08AtanIndex]
theorem q11EdgeS000G039082P08AtanRatio_exact : (q11EdgeS000G039082P08AtanReduced - (q11EdgeS000G039082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G039082P08AtanReduced * ((q11EdgeS000G039082P08AtanIndex : Rat) / 4)) = q11EdgeS000G039082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G039082P08AtanReduced = N3.frac (346996749850000000000) (5775570163668963972551) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G039082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G039082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G039082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G039082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5775570163668963972551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5775570163668963972551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((346996749850000000000 : Int) * 1 - (0 : Int) * 5775570163668963972551) * (5775570163668963972551 : Int) = (346996749850000000000 : Int) * 5775570163668963972551 * 1 := rfl
  have hBridge16 : (q11EdgeS000G039082P08AtanReduced - ((q11EdgeS000G039082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (346996749850000000000) (5775570163668963972551) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5775570163668963972551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (346996749850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5775570163668963972551 * 1 := rfl
  have hBridge22 : (q11EdgeS000G039082P08AtanReduced * ((q11EdgeS000G039082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G039082P08AtanReduced * ((q11EdgeS000G039082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5775570163668963972551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5775570163668963972551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (346996749850000000000 : Int) * 1 * (5775570163668963972551 : Int) = (346996749850000000000 : Int) * 5775570163668963972551 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082P08AtanReduced - ((q11EdgeS000G039082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082P08AtanReduced * ((q11EdgeS000G039082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (346996749850000000000) (5775570163668963972551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G039082P08AtanRatio = N3.frac (346996749850000000000) (5775570163668963972551) := rfl
  have hInt35 : (5775570163668963972551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5775570163668963972551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (346996749850000000000 : Int) * 5775570163668963972551 = (346996749850000000000 : Int) * 5775570163668963972551 := rfl
  have hBridge38 : ((q11EdgeS000G039082P08AtanReduced - ((q11EdgeS000G039082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082P08AtanReduced * ((q11EdgeS000G039082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G039082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G039082P08AtanDown_exact : rdn q11EdgeS000G039082P08AtanRatio = q11EdgeS000G039082P08AtanDown := by
  have hBridge1 : q11EdgeS000G039082P08AtanRatio = N3.frac (346996749850000000000) (5775570163668963972551) := rfl
  have hInt2 : 0 < (5775570163668963972551 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (66058752720 : Int) * 5775570163668963972551 ≤ (346996749850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1736964832264623411280 rfl
  have hInt4 : (346996749850000000000 : Int) * 1099511627776 < ((66058752720 : Int)+1) * 5775570163668963972551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4038605331404340561270 rfl
  have hBridge5 : (rdn q11EdgeS000G039082P08AtanRatio) = N3.frac (66058752720) 1099511627776 := root129_rdn_cert (66058752720 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082P08AtanDown = N3.frac (4128672045) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66058752720 : Int) * 68719476736 = (4128672045 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G039082P08AtanRatio) = q11EdgeS000G039082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G039082P08AtanUp_exact : rup q11EdgeS000G039082P08AtanRatio = q11EdgeS000G039082P08AtanUp := by
  have hBridge1 : q11EdgeS000G039082P08AtanRatio = N3.frac (346996749850000000000) (5775570163668963972551) := rfl
  have hInt2 : 0 < (5775570163668963972551 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((66058752721 : Int)-1) * 5775570163668963972551 < (346996749850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1736964832264623411279 rfl
  have hInt4 : (346996749850000000000 : Int) * 1099511627776 ≤ (66058752721 : Int) * 5775570163668963972551 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4038605331404340561271 rfl
  have hBridge5 : (rup q11EdgeS000G039082P08AtanRatio) = N3.frac (66058752721) 1099511627776 := root129_rup_cert (66058752721 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082P08AtanUp = N3.frac (66058752721) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66058752721 : Int) * 1099511627776 = (66058752721 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G039082P08AtanRatio) = q11EdgeS000G039082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G039082P08AtanH0 : Rat := ((180620663879730138604773665120491251249539310088836183385914893763922247834143125216518939797118848212241802177 : Rat) / (77 * 2 ^ 360))
def q11EdgeS000G039082P08AtanH1 : Rat := ((38211166681189815004447749637800190976853413127918859100779407252508236109790926989611957 : Rat) / (231 * 2 ^ 288))
def q11EdgeS000G039082P08AtanH2 : Rat := ((8088197447315966959814987185182482957669509976301407487790544641397 : Rat) / (385 * 2 ^ 216))
def q11EdgeS000G039082P08AtanH3 : Rat := ((244621533360313552623956986967583222264965751 : Rat) / (77 * 2 ^ 144))
def q11EdgeS000G039082P08AtanH4 : Rat := ((51792617915869617012431 : Rat) / (99 * 2 ^ 72))
def q11EdgeS000G039082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082P08AtanP1 : Rat := ((17045932855164482025 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G039082P08AtanP2 : Rat := ((290563826902775950133035917086548100625 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G039082P08AtanP3 : Rat := ((4952931483524353985717276626359826914021661066225703765625 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G039082P08AtanP4 : Rat := ((84427337504386344997884666266778131382823925259918838370000869971795125390625 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G039082P08AtanP5 : Rat := ((1439142726240079684250887050625184235357993787543677871049832577701550893569621951593753916015625 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G039082P08AtanP6 : Rat := ((24531530280486758017466210581772822758049986809006427787777398390670172099444347991216080386878245502317304931640625 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G039082P08AtanH6_exact : hsum (-q11EdgeS000G039082P08AtanDown ^ 2) 6 0 = q11EdgeS000G039082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G039082P08AtanDown = N3.frac (4128672045) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4128672045 : Int) * (4128672045 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17045932855164482025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P08AtanDown ^ 2) = (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) := pow_two q11EdgeS000G039082P08AtanDown
  have hBridge8 : (q11EdgeS000G039082P08AtanDown ^ 2) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P08AtanDown ^ 2)) = N3.frac (-17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G039082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G039082P08AtanH5_exact : hsum (-q11EdgeS000G039082P08AtanDown ^ 2) 5 1 = q11EdgeS000G039082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G039082P08AtanDown = N3.frac (4128672045) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4128672045 : Int) * (4128672045 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17045932855164482025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P08AtanDown ^ 2) = (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) := pow_two q11EdgeS000G039082P08AtanDown
  have hBridge8 : (q11EdgeS000G039082P08AtanDown ^ 2) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P08AtanDown ^ 2)) = N3.frac (-17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17045932855164482025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P08AtanDown ^ 2)) * q11EdgeS000G039082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082P08AtanDown ^ 2)) * q11EdgeS000G039082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082P08AtanDown ^ 2)) * q11EdgeS000G039082P08AtanH6)) = q11EdgeS000G039082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P08AtanDown ^ 2) 5 0 q11EdgeS000G039082P08AtanH6 q11EdgeS000G039082P08AtanH5 q11EdgeS000G039082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6175a90149936312 : q11EdgeS000G039082P08AtanH4 = N3.frac (51792617915869617012431) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G039082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P08AtanH4_exact : hsum (-q11EdgeS000G039082P08AtanDown ^ 2) 4 2 = q11EdgeS000G039082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G039082P08AtanDown = N3.frac (4128672045) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4128672045 : Int) * (4128672045 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17045932855164482025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P08AtanDown ^ 2) = (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) := pow_two q11EdgeS000G039082P08AtanDown
  have hBridge8 : (q11EdgeS000G039082P08AtanDown ^ 2) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P08AtanDown ^ 2)) = N3.frac (-17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P08AtanH4 = N3.frac (51792617915869617012431) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_6175a90149936312
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17045932855164482025 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-17045932855164482025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P08AtanDown ^ 2)) * q11EdgeS000G039082P08AtanH5) = N3.frac (-17045932855164482025) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-17045932855164482025 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51792617915869617012431 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082P08AtanDown ^ 2)) * q11EdgeS000G039082P08AtanH5)) = N3.frac (51792617915869617012431) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51792617915869617012431 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51792617915869617012431 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082P08AtanDown ^ 2)) * q11EdgeS000G039082P08AtanH5)) = q11EdgeS000G039082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P08AtanDown ^ 2) 4 1 q11EdgeS000G039082P08AtanH5 q11EdgeS000G039082P08AtanH4 q11EdgeS000G039082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_186feb5c4f317789 : q11EdgeS000G039082P08AtanH3 = N3.frac (244621533360313552623956986967583222264965751) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G039082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P08AtanH3_exact : hsum (-q11EdgeS000G039082P08AtanDown ^ 2) 3 3 = q11EdgeS000G039082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G039082P08AtanDown = N3.frac (4128672045) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4128672045 : Int) * (4128672045 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17045932855164482025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P08AtanDown ^ 2) = (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) := pow_two q11EdgeS000G039082P08AtanDown
  have hBridge8 : (q11EdgeS000G039082P08AtanDown ^ 2) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P08AtanDown ^ 2)) = N3.frac (-17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P08AtanH3 = N3.frac (244621533360313552623956986967583222264965751) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_186feb5c4f317789
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P08AtanH4 = N3.frac (51792617915869617012431) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_6175a90149936312
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17045932855164482025 : Int) * (51792617915869617012431 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-98094831931900276133702004506964900116975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P08AtanDown ^ 2)) * q11EdgeS000G039082P08AtanH4) = N3.frac (-98094831931900276133702004506964900116975) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-98094831931900276133702004506964900116975 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (244621533360313552623956986967583222264965751 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082P08AtanDown ^ 2)) * q11EdgeS000G039082P08AtanH4)) = N3.frac (244621533360313552623956986967583222264965751) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (244621533360313552623956986967583222264965751 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (244621533360313552623956986967583222264965751 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082P08AtanDown ^ 2)) * q11EdgeS000G039082P08AtanH4)) = q11EdgeS000G039082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P08AtanDown ^ 2) 3 2 q11EdgeS000G039082P08AtanH4 q11EdgeS000G039082P08AtanH3 q11EdgeS000G039082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_927443ac586d37c8 : q11EdgeS000G039082P08AtanH2 = N3.frac (8088197447315966959814987185182482957669509976301407487790544641397) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G039082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P08AtanH2_exact : hsum (-q11EdgeS000G039082P08AtanDown ^ 2) 2 4 = q11EdgeS000G039082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G039082P08AtanDown = N3.frac (4128672045) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4128672045 : Int) * (4128672045 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17045932855164482025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P08AtanDown ^ 2) = (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) := pow_two q11EdgeS000G039082P08AtanDown
  have hBridge8 : (q11EdgeS000G039082P08AtanDown ^ 2) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P08AtanDown ^ 2)) = N3.frac (-17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P08AtanH2 = N3.frac (8088197447315966959814987185182482957669509976301407487790544641397) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_927443ac586d37c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P08AtanH3 = N3.frac (244621533360313552623956986967583222264965751) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_186feb5c4f317789
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-17045932855164482025 : Int) * (244621533360313552623956986967583222264965751 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-4169802232587283184940189292028066177082473908174815758280125775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P08AtanDown ^ 2)) * q11EdgeS000G039082P08AtanH3) = N3.frac (-4169802232587283184940189292028066177082473908174815758280125775) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-4169802232587283184940189292028066177082473908174815758280125775 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8088197447315966959814987185182482957669509976301407487790544641397 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082P08AtanDown ^ 2)) * q11EdgeS000G039082P08AtanH3)) = N3.frac (8088197447315966959814987185182482957669509976301407487790544641397) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8088197447315966959814987185182482957669509976301407487790544641397 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8088197447315966959814987185182482957669509976301407487790544641397 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082P08AtanDown ^ 2)) * q11EdgeS000G039082P08AtanH3)) = q11EdgeS000G039082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P08AtanDown ^ 2) 2 3 q11EdgeS000G039082P08AtanH3 q11EdgeS000G039082P08AtanH2 q11EdgeS000G039082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f5fda6940f3e8803 : q11EdgeS000G039082P08AtanH1 = N3.frac (38211166681189815004447749637800190976853413127918859100779407252508236109790926989611957) (((231 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G039082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P08AtanH1_exact : hsum (-q11EdgeS000G039082P08AtanDown ^ 2) 1 5 = q11EdgeS000G039082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G039082P08AtanDown = N3.frac (4128672045) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4128672045 : Int) * (4128672045 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17045932855164482025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P08AtanDown ^ 2) = (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) := pow_two q11EdgeS000G039082P08AtanDown
  have hBridge8 : (q11EdgeS000G039082P08AtanDown ^ 2) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P08AtanDown ^ 2)) = N3.frac (-17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P08AtanH1 = N3.frac (38211166681189815004447749637800190976853413127918859100779407252508236109790926989611957) (((231 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_f5fda6940f3e8803
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P08AtanH2 = N3.frac (8088197447315966959814987185182482957669509976301407487790544641397) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_927443ac586d37c8
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-17045932855164482025 : Int) * (8088197447315966959814987185182482957669509976301407487790544641397 : Int) * (((77 * 2 ^ 288 : Nat) : Int) : Int) = (-27574174121252147172227823168337903627236827825638380712106322755015053391380975477785 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P08AtanDown ^ 2)) * q11EdgeS000G039082P08AtanH2) = N3.frac (-27574174121252147172227823168337903627236827825638380712106322755015053391380975477785) (((77 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 288 : Nat) : Int) + (-27574174121252147172227823168337903627236827825638380712106322755015053391380975477785 : Int) * 3) * (((231 * 2 ^ 288 : Nat) : Int) : Int) = (38211166681189815004447749637800190976853413127918859100779407252508236109790926989611957 : Int) * 3 * ((77 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082P08AtanDown ^ 2)) * q11EdgeS000G039082P08AtanH2)) = N3.frac (38211166681189815004447749637800190976853413127918859100779407252508236109790926989611957) (((231 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (38211166681189815004447749637800190976853413127918859100779407252508236109790926989611957 : Int) * ((231 * 2 ^ 288 : Nat) : Int) = (38211166681189815004447749637800190976853413127918859100779407252508236109790926989611957 : Int) * ((231 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082P08AtanDown ^ 2)) * q11EdgeS000G039082P08AtanH2)) = q11EdgeS000G039082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P08AtanDown ^ 2) 1 4 q11EdgeS000G039082P08AtanH2 q11EdgeS000G039082P08AtanH1 q11EdgeS000G039082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1444fa786b629713 : q11EdgeS000G039082P08AtanH0 = N3.frac (180620663879730138604773665120491251249539310088836183385914893763922247834143125216518939797118848212241802177) (((77 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G039082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P08AtanH0_exact : hsum (-q11EdgeS000G039082P08AtanDown ^ 2) 0 6 = q11EdgeS000G039082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G039082P08AtanDown = N3.frac (4128672045) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4128672045 : Int) * (4128672045 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17045932855164482025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P08AtanDown ^ 2) = (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) := pow_two q11EdgeS000G039082P08AtanDown
  have hBridge8 : (q11EdgeS000G039082P08AtanDown ^ 2) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P08AtanDown ^ 2)) = N3.frac (-17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P08AtanH0 = N3.frac (180620663879730138604773665120491251249539310088836183385914893763922247834143125216518939797118848212241802177) (((77 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_1444fa786b629713
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P08AtanH1 = N3.frac (38211166681189815004447749637800190976853413127918859100779407252508236109790926989611957) (((231 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_f5fda6940f3e8803
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-17045932855164482025 : Int) * (38211166681189815004447749637800190976853413127918859100779407252508236109790926989611957 : Int) * (((77 * 2 ^ 360 : Nat) : Int) : Int) = (-217114993855019942716340832287699858388246177104446658546511044057847099681724930185883078508341921217190975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((231 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P08AtanDown ^ 2)) * q11EdgeS000G039082P08AtanH1) = N3.frac (-217114993855019942716340832287699858388246177104446658546511044057847099681724930185883078508341921217190975) (((77 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 360 : Nat) : Int) + (-217114993855019942716340832287699858388246177104446658546511044057847099681724930185883078508341921217190975 : Int) * 1) * (((77 * 2 ^ 360 : Nat) : Int) : Int) = (180620663879730138604773665120491251249539310088836183385914893763922247834143125216518939797118848212241802177 : Int) * 1 * ((77 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082P08AtanDown ^ 2)) * q11EdgeS000G039082P08AtanH1)) = N3.frac (180620663879730138604773665120491251249539310088836183385914893763922247834143125216518939797118848212241802177) (((77 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (180620663879730138604773665120491251249539310088836183385914893763922247834143125216518939797118848212241802177 : Int) * ((77 * 2 ^ 360 : Nat) : Int) = (180620663879730138604773665120491251249539310088836183385914893763922247834143125216518939797118848212241802177 : Int) * ((77 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082P08AtanDown ^ 2)) * q11EdgeS000G039082P08AtanH1)) = q11EdgeS000G039082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P08AtanDown ^ 2) 0 5 q11EdgeS000G039082P08AtanH1 q11EdgeS000G039082P08AtanH0 q11EdgeS000G039082P08AtanH1_exact hBridge33
theorem q11EdgeS000G039082P08AtanP0_exact : (q11EdgeS000G039082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G039082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G039082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_43980322e9fe5fd2 : q11EdgeS000G039082P08AtanP1 = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G039082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P08AtanP1_exact : (q11EdgeS000G039082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G039082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G039082P08AtanP1 = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_43980322e9fe5fd2
  have hBridge2 : q11EdgeS000G039082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082P08AtanDown = N3.frac (4128672045) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4128672045 : Int) * (4128672045 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17045932855164482025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P08AtanDown ^ 2) = (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) := pow_two q11EdgeS000G039082P08AtanDown
  have hBridge10 : (q11EdgeS000G039082P08AtanDown ^ 2) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17045932855164482025 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17045932855164482025 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P08AtanP0 * (q11EdgeS000G039082P08AtanDown ^ 2)) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17045932855164482025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (17045932855164482025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P08AtanP0 * (q11EdgeS000G039082P08AtanDown ^ 2)) = q11EdgeS000G039082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P08AtanDown ^ 2) 0 q11EdgeS000G039082P08AtanP0 q11EdgeS000G039082P08AtanP1 q11EdgeS000G039082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_03e6c6824af46372 : q11EdgeS000G039082P08AtanP2 = N3.frac (290563826902775950133035917086548100625) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G039082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P08AtanP2_exact : (q11EdgeS000G039082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G039082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G039082P08AtanP2 = N3.frac (290563826902775950133035917086548100625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_03e6c6824af46372
  have hBridge2 : q11EdgeS000G039082P08AtanP1 = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_43980322e9fe5fd2
  have hBridge3 : q11EdgeS000G039082P08AtanDown = N3.frac (4128672045) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4128672045 : Int) * (4128672045 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17045932855164482025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P08AtanDown ^ 2) = (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) := pow_two q11EdgeS000G039082P08AtanDown
  have hBridge10 : (q11EdgeS000G039082P08AtanDown ^ 2) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17045932855164482025 : Int) * (17045932855164482025 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (290563826902775950133035917086548100625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P08AtanP1 * (q11EdgeS000G039082P08AtanDown ^ 2)) = N3.frac (290563826902775950133035917086548100625) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (290563826902775950133035917086548100625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (290563826902775950133035917086548100625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P08AtanP1 * (q11EdgeS000G039082P08AtanDown ^ 2)) = q11EdgeS000G039082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P08AtanDown ^ 2) 1 q11EdgeS000G039082P08AtanP1 q11EdgeS000G039082P08AtanP2 q11EdgeS000G039082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f563b4d27058ccdd : q11EdgeS000G039082P08AtanP3 = N3.frac (4952931483524353985717276626359826914021661066225703765625) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G039082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P08AtanP3_exact : (q11EdgeS000G039082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G039082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G039082P08AtanP3 = N3.frac (4952931483524353985717276626359826914021661066225703765625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_f563b4d27058ccdd
  have hBridge2 : q11EdgeS000G039082P08AtanP2 = N3.frac (290563826902775950133035917086548100625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_03e6c6824af46372
  have hBridge3 : q11EdgeS000G039082P08AtanDown = N3.frac (4128672045) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4128672045 : Int) * (4128672045 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17045932855164482025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P08AtanDown ^ 2) = (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) := pow_two q11EdgeS000G039082P08AtanDown
  have hBridge10 : (q11EdgeS000G039082P08AtanDown ^ 2) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (290563826902775950133035917086548100625 : Int) * (17045932855164482025 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (4952931483524353985717276626359826914021661066225703765625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P08AtanP2 * (q11EdgeS000G039082P08AtanDown ^ 2)) = N3.frac (4952931483524353985717276626359826914021661066225703765625) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4952931483524353985717276626359826914021661066225703765625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (4952931483524353985717276626359826914021661066225703765625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P08AtanP2 * (q11EdgeS000G039082P08AtanDown ^ 2)) = q11EdgeS000G039082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P08AtanDown ^ 2) 2 q11EdgeS000G039082P08AtanP2 q11EdgeS000G039082P08AtanP3 q11EdgeS000G039082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0cfbf6d7dd89678e : q11EdgeS000G039082P08AtanP4 = N3.frac (84427337504386344997884666266778131382823925259918838370000869971795125390625) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G039082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P08AtanP4_exact : (q11EdgeS000G039082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G039082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G039082P08AtanP4 = N3.frac (84427337504386344997884666266778131382823925259918838370000869971795125390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_0cfbf6d7dd89678e
  have hBridge2 : q11EdgeS000G039082P08AtanP3 = N3.frac (4952931483524353985717276626359826914021661066225703765625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_f563b4d27058ccdd
  have hBridge3 : q11EdgeS000G039082P08AtanDown = N3.frac (4128672045) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4128672045 : Int) * (4128672045 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17045932855164482025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P08AtanDown ^ 2) = (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) := pow_two q11EdgeS000G039082P08AtanDown
  have hBridge10 : (q11EdgeS000G039082P08AtanDown ^ 2) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4952931483524353985717276626359826914021661066225703765625 : Int) * (17045932855164482025 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (84427337504386344997884666266778131382823925259918838370000869971795125390625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P08AtanP3 * (q11EdgeS000G039082P08AtanDown ^ 2)) = N3.frac (84427337504386344997884666266778131382823925259918838370000869971795125390625) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84427337504386344997884666266778131382823925259918838370000869971795125390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (84427337504386344997884666266778131382823925259918838370000869971795125390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P08AtanP3 * (q11EdgeS000G039082P08AtanDown ^ 2)) = q11EdgeS000G039082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P08AtanDown ^ 2) 3 q11EdgeS000G039082P08AtanP3 q11EdgeS000G039082P08AtanP4 q11EdgeS000G039082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_967a2ff320ef23e3 : q11EdgeS000G039082P08AtanP5 = N3.frac (1439142726240079684250887050625184235357993787543677871049832577701550893569621951593753916015625) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G039082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P08AtanP5_exact : (q11EdgeS000G039082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G039082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G039082P08AtanP5 = N3.frac (1439142726240079684250887050625184235357993787543677871049832577701550893569621951593753916015625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_967a2ff320ef23e3
  have hBridge2 : q11EdgeS000G039082P08AtanP4 = N3.frac (84427337504386344997884666266778131382823925259918838370000869971795125390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_0cfbf6d7dd89678e
  have hBridge3 : q11EdgeS000G039082P08AtanDown = N3.frac (4128672045) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4128672045 : Int) * (4128672045 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17045932855164482025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P08AtanDown ^ 2) = (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) := pow_two q11EdgeS000G039082P08AtanDown
  have hBridge10 : (q11EdgeS000G039082P08AtanDown ^ 2) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84427337504386344997884666266778131382823925259918838370000869971795125390625 : Int) * (17045932855164482025 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (1439142726240079684250887050625184235357993787543677871049832577701550893569621951593753916015625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P08AtanP4 * (q11EdgeS000G039082P08AtanDown ^ 2)) = N3.frac (1439142726240079684250887050625184235357993787543677871049832577701550893569621951593753916015625) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1439142726240079684250887050625184235357993787543677871049832577701550893569621951593753916015625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (1439142726240079684250887050625184235357993787543677871049832577701550893569621951593753916015625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P08AtanP4 * (q11EdgeS000G039082P08AtanDown ^ 2)) = q11EdgeS000G039082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P08AtanDown ^ 2) 4 q11EdgeS000G039082P08AtanP4 q11EdgeS000G039082P08AtanP5 q11EdgeS000G039082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8dcf768132d58852 : q11EdgeS000G039082P08AtanP6 = N3.frac (24531530280486758017466210581772822758049986809006427787777398390670172099444347991216080386878245502317304931640625) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G039082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P08AtanP6_exact : (q11EdgeS000G039082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G039082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G039082P08AtanP6 = N3.frac (24531530280486758017466210581772822758049986809006427787777398390670172099444347991216080386878245502317304931640625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_8dcf768132d58852
  have hBridge2 : q11EdgeS000G039082P08AtanP5 = N3.frac (1439142726240079684250887050625184235357993787543677871049832577701550893569621951593753916015625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_967a2ff320ef23e3
  have hBridge3 : q11EdgeS000G039082P08AtanDown = N3.frac (4128672045) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4128672045 : Int) * (4128672045 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17045932855164482025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P08AtanDown ^ 2) = (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanDown) := pow_two q11EdgeS000G039082P08AtanDown
  have hBridge10 : (q11EdgeS000G039082P08AtanDown ^ 2) = N3.frac (17045932855164482025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1439142726240079684250887050625184235357993787543677871049832577701550893569621951593753916015625 : Int) * (17045932855164482025 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (24531530280486758017466210581772822758049986809006427787777398390670172099444347991216080386878245502317304931640625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P08AtanP5 * (q11EdgeS000G039082P08AtanDown ^ 2)) = N3.frac (24531530280486758017466210581772822758049986809006427787777398390670172099444347991216080386878245502317304931640625) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24531530280486758017466210581772822758049986809006427787777398390670172099444347991216080386878245502317304931640625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (24531530280486758017466210581772822758049986809006427787777398390670172099444347991216080386878245502317304931640625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P08AtanP5 * (q11EdgeS000G039082P08AtanDown ^ 2)) = q11EdgeS000G039082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P08AtanDown ^ 2) 5 q11EdgeS000G039082P08AtanP5 q11EdgeS000G039082P08AtanP6 q11EdgeS000G039082P08AtanP5_exact hBridge19
def q11EdgeS000G039082P08AtanSeries : QI := ⟨((45780534727247519087590352688898712171529031186338123526376527175560109361576670697787456524607349247187409646423620201588942667225070271018695 : Rat) / (1001 * 2 ^ 468)), ((45780534727941395276071153285477980507535103484613630637209329921889787313617042111806782133258398868518414333500034058055730925889072323545401 : Rat) / (1001 * 2 ^ 468))⟩
def q11EdgeS000G039082P08AtanShifted : QI := ⟨((45780534727247519087590352688898712171529031186338123526376527175560109361576670697787456524607349247187409646423620201588942667225070271018695 : Rat) / (1001 * 2 ^ 468)), ((45780534727941395276071153285477980507535103484613630637209329921889787313617042111806782133258398868518414333500034058055730925889072323545401 : Rat) / (1001 * 2 ^ 468))⟩
def q11EdgeS000G039082P08AtanPositive : QI := ⟨((109919759373274161570825014548544776014544190811995359817574980410892287325595832972571534885808873101627329616356969087093361537670431396528373595585122915863 : Rat) / (95462799072265625 * 2 ^ 468)), ((109919759373340334761160797509019272354512265071083996996484081323240760339477600185328168254265321208134027618559819119498891139583153214718932988712451582441 : Rat) / (95462799072265625 * 2 ^ 468))⟩
def q11EdgeS000G039082P08AtanValue : QI := ⟨((830564692009 : Rat) / 549755813888), ((415282346005 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_e9d6385023dd906d : q11EdgeS000G039082P08AtanSeries.lo = N3.frac (45780534727247519087590352688898712171529031186338123526376527175560109361576670697787456524607349247187409646423620201588942667225070271018695) (((1001 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G039082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d2b685d0e20b5a3 : q11EdgeS000G039082P08AtanSeries.hi = N3.frac (45780534727941395276071153285477980507535103484613630637209329921889787313617042111806782133258398868518414333500034058055730925889072323545401) (((1001 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G039082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P08AtanSeries_exact : atser q11EdgeS000G039082P08AtanRatio = q11EdgeS000G039082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G039082P08AtanRatio q11EdgeS000G039082P08AtanDown q11EdgeS000G039082P08AtanUp q11EdgeS000G039082P08AtanH0 q11EdgeS000G039082P08AtanP6 q11EdgeS000G039082P08AtanSeries
    q11EdgeS000G039082P08AtanDown_exact q11EdgeS000G039082P08AtanUp_exact q11EdgeS000G039082P08AtanH0_exact q11EdgeS000G039082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P08AtanDown = N3.frac (4128672045) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G039082P08AtanUp = N3.frac (66058752721) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G039082P08AtanH0 = N3.frac (180620663879730138604773665120491251249539310088836183385914893763922247834143125216518939797118848212241802177) (((77 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_1444fa786b629713
  have hBridge7 : q11EdgeS000G039082P08AtanP6 = N3.frac (24531530280486758017466210581772822758049986809006427787777398390670172099444347991216080386878245502317304931640625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_8dcf768132d58852
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (4128672045 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4128672045 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G039082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (4128672045 : Int) * (180620663879730138604773665120491251249539310088836183385914893763922247834143125216518939797118848212241802177 : Int) * (((77 * 2 ^ 396 : Nat) : Int) : Int) = (745723485709583065401504334735163785701044268692364416929920268632250614186388517610376318953402560156480955428600041965 : Int) * 68719476736 * ((77 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanH0) = N3.frac (745723485709583065401504334735163785701044268692364416929920268632250614186388517610376318953402560156480955428600041965) (((77 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4128672045 : Int) * (24531530280486758017466210581772822758049986809006427787777398390670172099444347991216080386878245502317304931640625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (101282643290116686819392365361048639861900779250963592632707737418387928362314839584585736647776997024064439591005284423828125 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanP6) = N3.frac (101282643290116686819392365361048639861900779250963592632707737418387928362314839584585736647776997024064439591005284423828125) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (101282643290116686819392365361048639861900779250963592632707737418387928362314839584585736647776997024064439591005284423828125 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (101282643290116686819392365361048639861900779250963592632707737418387928362314839584585736647776997024064439591005284423828125 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanP6) / (13 : Rat)) = N3.frac (101282643290116686819392365361048639861900779250963592632707737418387928362314839584585736647776997024064439591005284423828125) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((745723485709583065401504334735163785701044268692364416929920268632250614186388517610376318953402560156480955428600041965 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (101282643290116686819392365361048639861900779250963592632707737418387928362314839584585736647776997024064439591005284423828125 : Int) * ((77 * 2 ^ 396 : Nat) : Int)) * (((1001 * 2 ^ 468 : Nat) : Int) : Int) = (45780534727247519087590352688898712171529031186338123526376527175560109361576670697787456524607349247187409646423620201588942667225070271018695 : Int) * ((77 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanH0) - ((q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanP6) / (13 : Rat))) = N3.frac (45780534727247519087590352688898712171529031186338123526376527175560109361576670697787456524607349247187409646423620201588942667225070271018695) (((1001 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((745723485709583065401504334735163785701044268692364416929920268632250614186388517610376318953402560156480955428600041965 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (101282643290116686819392365361048639861900779250963592632707737418387928362314839584585736647776997024064439591005284423828125 : Int) * ((77 * 2 ^ 396 : Nat) : Int)) * (((1001 * 2 ^ 468 : Nat) : Int) : Int) = (45780534727247534685117419366868482357953296787828662259096531823953374798568233129528424321092645273390853404081161907512639682038871540549945 : Int) * ((77 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanH0) + ((q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanP6) / (13 : Rat))) = N3.frac (45780534727247534685117419366868482357953296787828662259096531823953374798568233129528424321092645273390853404081161907512639682038871540549945) (((1001 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((66058752721 : Int) * 68719476736 - (4128672045 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS000G039082P08AtanUp - q11EdgeS000G039082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((45780534727247534685117419366868482357953296787828662259096531823953374798568233129528424321092645273390853404081161907512639682038871540549945 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 468 : Nat) : Int)) * (((1001 * 2 ^ 468 : Nat) : Int) : Int) = (45780534727941395276071153285477980507535103484613630637209329921889787313617042111806782133258398868518414333500034058055730925889072323545401 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanH0) + ((q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G039082P08AtanUp - q11EdgeS000G039082P08AtanDown)) = N3.frac (45780534727941395276071153285477980507535103484613630637209329921889787313617042111806782133258398868518414333500034058055730925889072323545401) (((1001 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G039082P08AtanSeries.lo = N3.frac (45780534727247519087590352688898712171529031186338123526376527175560109361576670697787456524607349247187409646423620201588942667225070271018695) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e9d6385023dd906d
  have hBridge52 : q11EdgeS000G039082P08AtanSeries.hi = N3.frac (45780534727941395276071153285477980507535103484613630637209329921889787313617042111806782133258398868518414333500034058055730925889072323545401) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d2b685d0e20b5a3
  have hInt53 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (45780534727247519087590352688898712171529031186338123526376527175560109361576670697787456524607349247187409646423620201588942667225070271018695 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) = (45780534727247519087590352688898712171529031186338123526376527175560109361576670697787456524607349247187409646423620201588942667225070271018695 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanH0) - ((q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanP6) / (13 : Rat))) = q11EdgeS000G039082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (45780534727941395276071153285477980507535103484613630637209329921889787313617042111806782133258398868518414333500034058055730925889072323545401 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) = (45780534727941395276071153285477980507535103484613630637209329921889787313617042111806782133258398868518414333500034058055730925889072323545401 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanH0) + ((q11EdgeS000G039082P08AtanDown * q11EdgeS000G039082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G039082P08AtanUp - q11EdgeS000G039082P08AtanDown)) = q11EdgeS000G039082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7621e379528bde5e : q11EdgeS000G039082P08AtanShifted.lo = N3.frac (45780534727247519087590352688898712171529031186338123526376527175560109361576670697787456524607349247187409646423620201588942667225070271018695) (((1001 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G039082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ef0493905df45a8 : q11EdgeS000G039082P08AtanShifted.hi = N3.frac (45780534727941395276071153285477980507535103484613630637209329921889787313617042111806782133258398868518414333500034058055730925889072323545401) (((1001 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G039082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P08AtanShifted_exact : atanS q11EdgeS000G039082P08AtanReduced = q11EdgeS000G039082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G039082P08AtanReduced q11EdgeS000G039082P08AtanRatio q11EdgeS000G039082P08AtanIndex q11EdgeS000G039082P08AtanSeries q11EdgeS000G039082P08AtanShifted
    q11EdgeS000G039082P08AtanIndex_exact q11EdgeS000G039082P08AtanRatio_exact q11EdgeS000G039082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P08AtanSeries.lo = N3.frac (45780534727247519087590352688898712171529031186338123526376527175560109361576670697787456524607349247187409646423620201588942667225070271018695) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e9d6385023dd906d
  have hBridge5 : q11EdgeS000G039082P08AtanSeries.hi = N3.frac (45780534727941395276071153285477980507535103484613630637209329921889787313617042111806782133258398868518414333500034058055730925889072323545401) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d2b685d0e20b5a3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) + (45780534727247519087590352688898712171529031186338123526376527175560109361576670697787456524607349247187409646423620201588942667225070271018695 : Int) * 1) * (((1001 * 2 ^ 468 : Nat) : Int) : Int) = (45780534727247519087590352688898712171529031186338123526376527175560109361576670697787456524607349247187409646423620201588942667225070271018695 : Int) * 1 * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G039082P08AtanSeries.lo) = N3.frac (45780534727247519087590352688898712171529031186338123526376527175560109361576670697787456524607349247187409646423620201588942667225070271018695) (((1001 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) + (45780534727941395276071153285477980507535103484613630637209329921889787313617042111806782133258398868518414333500034058055730925889072323545401 : Int) * 1) * (((1001 * 2 ^ 468 : Nat) : Int) : Int) = (45780534727941395276071153285477980507535103484613630637209329921889787313617042111806782133258398868518414333500034058055730925889072323545401 : Int) * 1 * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G039082P08AtanSeries.hi) = N3.frac (45780534727941395276071153285477980507535103484613630637209329921889787313617042111806782133258398868518414333500034058055730925889072323545401) (((1001 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G039082P08AtanShifted.lo = N3.frac (45780534727247519087590352688898712171529031186338123526376527175560109361576670697787456524607349247187409646423620201588942667225070271018695) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7621e379528bde5e
  have hBridge17 : q11EdgeS000G039082P08AtanShifted.hi = N3.frac (45780534727941395276071153285477980507535103484613630637209329921889787313617042111806782133258398868518414333500034058055730925889072323545401) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2ef0493905df45a8
  have hInt18 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (45780534727247519087590352688898712171529031186338123526376527175560109361576670697787456524607349247187409646423620201588942667225070271018695 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) = (45780534727247519087590352688898712171529031186338123526376527175560109361576670697787456524607349247187409646423620201588942667225070271018695 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G039082P08AtanSeries.lo) = q11EdgeS000G039082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (45780534727941395276071153285477980507535103484613630637209329921889787313617042111806782133258398868518414333500034058055730925889072323545401 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) = (45780534727941395276071153285477980507535103484613630637209329921889787313617042111806782133258398868518414333500034058055730925889072323545401 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G039082P08AtanSeries.hi) = q11EdgeS000G039082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G039082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fcd25b1fab670624 : q11EdgeS000G039082P08AtanPositive.lo = N3.frac (109919759373274161570825014548544776014544190811995359817574980410892287325595832972571534885808873101627329616356969087093361537670431396528373595585122915863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G039082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3bc544798c0fc05 : q11EdgeS000G039082P08AtanPositive.hi = N3.frac (109919759373340334761160797509019272354512265071083996996484081323240760339477600185328168254265321208134027618559819119498891139583153214718932988712451582441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G039082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P08AtanPositive_exact : atanP q11EdgeS000G039082P08AtanMagnitude = q11EdgeS000G039082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G039082P08AtanMagnitude q11EdgeS000G039082P08AtanReduced q11EdgeS000G039082P08AtanShifted q11EdgeS000G039082P08AtanPositive
    q11EdgeS000G039082P08AtanReduced_exact q11EdgeS000G039082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P08AtanMagnitude = N3.frac (5775570163668963972551) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (1 : Int) * 346996749850000000000 < (5775570163668963972551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5428573413818963972550 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G039082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G039082P08AtanShifted.lo = N3.frac (45780534727247519087590352688898712171529031186338123526376527175560109361576670697787456524607349247187409646423620201588942667225070271018695) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7621e379528bde5e
  have hBridge24 : q11EdgeS000G039082P08AtanShifted.hi = N3.frac (45780534727941395276071153285477980507535103484613630637209329921889787313617042111806782133258398868518414333500034058055730925889072323545401) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2ef0493905df45a8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) - (45780534727941395276071153285477980507535103484613630637209329921889787313617042111806782133258398868518414333500034058055730925889072323545401 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (109919759373274161570825014548544776014544190811995359817574980410892287325595832972571534885808873101627329616356969087093361537670431396528373595585122915863 : Int) * 100000000000000000000 * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082P08AtanShifted.hi) = N3.frac (109919759373274161570825014548544776014544190811995359817574980410892287325595832972571534885808873101627329616356969087093361537670431396528373595585122915863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) - (45780534727247519087590352688898712171529031186338123526376527175560109361576670697787456524607349247187409646423620201588942667225070271018695 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (109919759373340334761160797509019272354512265071083996996484081323240760339477600185328168254265321208134027618559819119498891139583153214718932988712451582441 : Int) * 200000000000000000000 * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082P08AtanShifted.lo) = N3.frac (109919759373340334761160797509019272354512265071083996996484081323240760339477600185328168254265321208134027618559819119498891139583153214718932988712451582441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G039082P08AtanPositive.lo = N3.frac (109919759373274161570825014548544776014544190811995359817574980410892287325595832972571534885808873101627329616356969087093361537670431396528373595585122915863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fcd25b1fab670624
  have hBridge46 : q11EdgeS000G039082P08AtanPositive.hi = N3.frac (109919759373340334761160797509019272354512265071083996996484081323240760339477600185328168254265321208134027618559819119498891139583153214718932988712451582441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f3bc544798c0fc05
  have hInt47 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (109919759373274161570825014548544776014544190811995359817574980410892287325595832972571534885808873101627329616356969087093361537670431396528373595585122915863 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (109919759373274161570825014548544776014544190811995359817574980410892287325595832972571534885808873101627329616356969087093361537670431396528373595585122915863 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082P08AtanShifted.hi) = q11EdgeS000G039082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (109919759373340334761160797509019272354512265071083996996484081323240760339477600185328168254265321208134027618559819119498891139583153214718932988712451582441 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (109919759373340334761160797509019272354512265071083996996484081323240760339477600185328168254265321208134027618559819119498891139583153214718932988712451582441 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082P08AtanShifted.lo) = q11EdgeS000G039082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G039082P08AtanValue_exact : atanI q11EdgeS000G039082P08AtanArgument = q11EdgeS000G039082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G039082P08AtanArgument q11EdgeS000G039082P08AtanMagnitude q11EdgeS000G039082P08AtanPositive q11EdgeS000G039082P08AtanValue
    q11EdgeS000G039082P08AtanMagnitude_exact q11EdgeS000G039082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P08AtanArgument = N3.frac (5775570163668963972551) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (0 : Int) * 346996749850000000000 ≤ (5775570163668963972551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5775570163668963972551 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G039082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082P08AtanPositive.lo = N3.frac (109919759373274161570825014548544776014544190811995359817574980410892287325595832972571534885808873101627329616356969087093361537670431396528373595585122915863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fcd25b1fab670624
  have hBridge10 : q11EdgeS000G039082P08AtanPositive.hi = N3.frac (109919759373340334761160797509019272354512265071083996996484081323240760339477600185328168254265321208134027618559819119498891139583153214718932988712451582441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f3bc544798c0fc05
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1661129384018 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) ≤ (109919759373274161570825014548544776014544190811995359817574980410892287325595832972571534885808873101627329616356969087093361537670431396528373595585122915863 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 58907434787809132922691965399080245675179000538864658682341313546369977808352093688823429860962353762389732855815010189835087111955489870856424389566621810688 rfl
  have hInt13 : (109919759373274161570825014548544776014544190811995359817574980410892287325595832972571534885808873101627329616356969087093361537670431396528373595585122915863 : Int) * 1099511627776 < ((1661129384018 : Int)+1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13849121514181116821295347770509008213620499665935879151835855391612014931799038436128294315485379150242595556972234221311726511068837194743575610433378189311 rfl
  have hBridge14 : (rdn q11EdgeS000G039082P08AtanPositive.lo) = N3.frac (1661129384018) 1099511627776 := root129_rdn_cert (1661129384018 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1661129384020 : Int)-1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) < (109919759373340334761160797509019272354512265071083996996484081323240760339477600185328168254265321208134027618559819119498891139583153214718932988712451582441 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 58909070707046678069462392321542608268972127181882200925080407049538497573753428657058935832967158298660277319645967321098322890303448098692273809290969481215 rfl
  have hInt17 : (109919759373340334761160797509019272354512265071083996996484081323240760339477600185328168254265321208134027618559819119498891139583153214718932988712451582441 : Int) * 1099511627776 ≤ (1661129384020 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13847485594943571674524920848046645619827373022918336909096761888443495166397703467892788343480574613972051093141277090048490732720878966907726190709030518784 rfl
  have hBridge18 : (rup q11EdgeS000G039082P08AtanPositive.hi) = N3.frac (1661129384020) 1099511627776 := root129_rup_cert (1661129384020 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G039082P08AtanValue.lo = N3.frac (830564692009) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G039082P08AtanValue.hi = N3.frac (415282346005) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1661129384018 : Int) * 549755813888 = (830564692009 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G039082P08AtanPositive.lo) = q11EdgeS000G039082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1661129384020 : Int) * 274877906944 = (415282346005 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G039082P08AtanPositive.hi) = q11EdgeS000G039082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G039082P08 : EV := ⟨⟨((-484812826673 : Rat) / 549755813888), ((-242406412835 : Rat) / 274877906944)⟩, ⟨((39880010075 : Rat) / 274877906944), ((319040084073 : Rat) / 2199023255552)⟩, ⟨((830564692009 : Rat) / 549755813888), ((415282346005 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G039082P08AtU_exact : edge q11EdgeS000G039082P08U q11EdgeS000G039082Y = q11EdgeS000G039082P08 := by
  refine q11Edge082_exact q11EdgeS000G039082P08U q11EdgeS000G039082Y q11EdgeS000G039082P08LogArgument q11EdgeS000G039082P08AtanArgument q11EdgeS000G039082P08LogValue q11EdgeS000G039082P08AtanValue q11EdgeS000G039082P08
    q11EdgeS000G039082P08LogArgument_exact q11EdgeS000G039082P08AtanArgument_exact q11EdgeS000G039082P08LogValue_exact q11EdgeS000G039082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P08U = N3.frac (5775570163668963972551) (5004592084224422245000) := rfl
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
  have hInt18 : (0 : Int) * 5004592084224422245000 ≤ (5775570163668963972551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5775570163668963972551 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G039082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000918416844884449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000918416844884448 rfl
  have hInt22 : (0 : Int) * 1000918416844884449 ≤ (69399349970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69399349970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G039082P08LogValue.lo = N3.frac (39880010075) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G039082P08LogValue.hi = N3.frac (319040084073) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (39880010075 : Int) * (274877906944 : Int) = (39880010075 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P08LogValue.lo) = N3.frac (39880010075) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (319040084073 : Int) * (2199023255552 : Int) = (319040084073 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P08LogValue.hi) = N3.frac (319040084073) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G039082P08AtanValue.lo = N3.frac (830564692009) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G039082P08AtanValue.hi = N3.frac (415282346005) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((39880010075 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-234997896869 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P08LogValue.lo) - (1 : Rat)) = N3.frac (-234997896869) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1375651797220119748273273569280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5775570163668963972551 : Int) * (-234997896869 : Int) * (1375651797220119748273273569280000 : Int) = (-1357246841681552646277616444842819 : Int) * 5004592084224422245000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P08LogValue.lo) - (1 : Rat))) = N3.frac (-1357246841681552646277616444842819) (1375651797220119748273273569280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4298911866312874213353979904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (69399349970000000 : Int) * (830564692009 : Int) * (4298911866312874213353979904 : Int) = (450317576042639479607265625 : Int) * 1000918416844884449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G039082Y * q11EdgeS000G039082P08AtanValue.lo) = N3.frac (450317576042639479607265625) (4298911866312874213353979904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1375651797220119748273273569280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4298911866312874213353979904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1375651797220119748273273569280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1357246841681552646277616444842819 : Int) * 4298911866312874213353979904 + (450317576042639479607265625 : Int) * 1375651797220119748273273569280000) * (1375651797220119748273273569280000 : Int) = (-1213145217347908012803291444842819 : Int) * 1375651797220119748273273569280000 * 4298911866312874213353979904 := rfl
  have hBridge57 : ((q11EdgeS000G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P08AtanValue.lo)) = N3.frac (-1213145217347908012803291444842819) (1375651797220119748273273569280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((319040084073 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879983171479 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1879983171479) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11005214377760957986186188554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5775570163668963972551 : Int) * (-1879983171479 : Int) * (11005214377760957986186188554240000 : Int) = (-10857974713393865991798619682072929 : Int) * 5004592084224422245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10857974713393865991798619682072929) (11005214377760957986186188554240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149455933156437106676989952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (69399349970000000 : Int) * (415282346005 : Int) * (2149455933156437106676989952 : Int) = (225158788021590831014453125 : Int) * 1000918416844884449 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G039082Y * q11EdgeS000G039082P08AtanValue.hi) = N3.frac (225158788021590831014453125) (2149455933156437106676989952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11005214377760957986186188554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149455933156437106676989952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (379490150957274413316765122560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10857974713393865991798619682072929 : Int) * 2149455933156437106676989952 + (225158788021590831014453125 : Int) * 11005214377760957986186188554240000) * (379490150957274413316765122560000 : Int) = (-334660748921493825413952402830101 : Int) * 11005214377760957986186188554240000 * 2149455933156437106676989952 := rfl
  have hBridge77 : ((q11EdgeS000G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P08AtanValue.hi)) = N3.frac (-334660748921493825413952402830101) (379490150957274413316765122560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1375651797220119748273273569280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-969625653346 : Int) * 1375651797220119748273273569280000 ≤ (-1213145217347908012803291444842819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1290064630169514553650555656339456 rfl
  have hInt80 : (-1213145217347908012803291444842819 : Int) * 1099511627776 < ((-969625653346 : Int)+1) * 1375651797220119748273273569280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85587167050605194622717912940543 rfl
  have hBridge81 : (rdn ((q11EdgeS000G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P08AtanValue.lo))) = N3.frac (-969625653346) 1099511627776 := root129_rdn_cert (-969625653346 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (379490150957274413316765122560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-969625651340 : Int)-1) * 379490150957274413316765122560000 < (-334660748921493825413952402830101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34705259914062659840873672474623 rfl
  have hInt84 : (-334660748921493825413952402830101 : Int) * 1099511627776 ≤ (-969625651340 : Int) * 379490150957274413316765122560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344784891043211753475891450085376 rfl
  have hBridge85 : (rup ((q11EdgeS000G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P08AtanValue.hi))) = N3.frac (-969625651340) 1099511627776 := root129_rup_cert (-969625651340 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G039082P08.g.lo = N3.frac (-484812826673) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-969625653346 : Int) * 549755813888 = (-484812826673 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P08AtanValue.lo))) = q11EdgeS000G039082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G039082P08.g.hi = N3.frac (-242406412835) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-969625651340 : Int) * 274877906944 = (-242406412835 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P08AtanValue.hi))) = q11EdgeS000G039082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G039082P08.l.lo = N3.frac (39880010075) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (39880010075 : Int) * 274877906944 = (39880010075 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P08LogValue.lo) = q11EdgeS000G039082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G039082P08.l.hi = N3.frac (319040084073) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (319040084073 : Int) * 2199023255552 = (319040084073 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P08LogValue.hi) = q11EdgeS000G039082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G039082P08.a.lo = N3.frac (830564692009) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (830564692009 : Int) * 549755813888 = (830564692009 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G039082P08AtanValue.lo = q11EdgeS000G039082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G039082P08.a.hi = N3.frac (415282346005) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (415282346005 : Int) * 274877906944 = (415282346005 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G039082P08AtanValue.hi = q11EdgeS000G039082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G039082P08_exact : edge (q11EdgeS000G039082X - pinnedEdge 8) q11EdgeS000G039082Y = q11EdgeS000G039082P08 := by
  rw [q11EdgeS000G039082P08U_exact]
  exact q11EdgeS000G039082P08AtU_exact

end Li2Lean.P0.Q11Data
end
