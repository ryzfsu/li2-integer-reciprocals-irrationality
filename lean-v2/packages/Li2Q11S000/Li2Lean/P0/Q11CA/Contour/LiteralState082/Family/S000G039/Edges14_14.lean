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
def q11EdgeS000G039082E0U : Rat := ((12031310268949491778801 : Rat) / 5004592084224422245000)
def q11EdgeS000G039082E0LogArgument : Rat := ((144872833532135955675264146695346687112997601 : Rat) / 25045941929481746637651382504050840025000000)
def q11EdgeS000G039082E0AtanArgument : Rat := ((12031310268949491778801 : Rat) / 346996749850000000000)
theorem q11EdgeS000G039082E0U_exact : q11EdgeS000G039082X = q11EdgeS000G039082E0U := by
  have hBridge1 : q11EdgeS000G039082X = N3.frac (12031310268949491778801) (5004592084224422245000) := rfl
  have hBridge2 : q11EdgeS000G039082E0U = N3.frac (12031310268949491778801) (5004592084224422245000) := rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031310268949491778801 : Int) * 5004592084224422245000 = (12031310268949491778801 : Int) * 5004592084224422245000 := rfl
  have hBridge6 : q11EdgeS000G039082X = q11EdgeS000G039082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G039082E0LogArgument_exact : q11EdgeS000G039082E0U ^ 2 + q11EdgeS000G039082Y ^ 2 = q11EdgeS000G039082E0LogArgument := by
  have hBridge1 : q11EdgeS000G039082E0U = N3.frac (12031310268949491778801) (5004592084224422245000) := rfl
  have hInt2 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031310268949491778801 : Int) * (12031310268949491778801 : Int) * (25045941929481746637651382504050840025000000 : Int) = (144752426787729492200241646695346687112997601 : Int) * 5004592084224422245000 * 5004592084224422245000 := rfl
  have hBridge6 : (q11EdgeS000G039082E0U * q11EdgeS000G039082E0U) = N3.frac (144752426787729492200241646695346687112997601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E0U ^ 2) = (q11EdgeS000G039082E0U * q11EdgeS000G039082E0U) := pow_two q11EdgeS000G039082E0U
  have hBridge8 : (q11EdgeS000G039082E0U ^ 2) = N3.frac (144752426787729492200241646695346687112997601) (25045941929481746637651382504050840025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144752426787729492200241646695346687112997601 : Int) * 1001837677179269865506055300162033601 + (4816269776258539000900000000000000 : Int) * 25045941929481746637651382504050840025000000) * (25045941929481746637651382504050840025000000 : Int) = (144872833532135955675264146695346687112997601 : Int) * 25045941929481746637651382504050840025000000 * 1001837677179269865506055300162033601 := rfl
  have hBridge21 : ((q11EdgeS000G039082E0U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = N3.frac (144872833532135955675264146695346687112997601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G039082E0LogArgument = N3.frac (144872833532135955675264146695346687112997601) (25045941929481746637651382504050840025000000) := rfl
  have hInt23 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144872833532135955675264146695346687112997601 : Int) * 25045941929481746637651382504050840025000000 = (144872833532135955675264146695346687112997601 : Int) * 25045941929481746637651382504050840025000000 := rfl
  have hBridge26 : ((q11EdgeS000G039082E0U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = q11EdgeS000G039082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G039082E0AtanArgument_exact : q11EdgeS000G039082E0U / q11EdgeS000G039082Y = q11EdgeS000G039082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G039082E0U = N3.frac (12031310268949491778801) (5004592084224422245000) := rfl
  have hBridge2 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69399349970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12031310268949491778801 : Int) * 1000918416844884449 * (346996749850000000000 : Int) = (12031310268949491778801 : Int) * 5004592084224422245000 * (69399349970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G039082E0U / q11EdgeS000G039082Y) = N3.frac (12031310268949491778801) (346996749850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G039082E0AtanArgument = N3.frac (12031310268949491778801) (346996749850000000000) := rfl
  have hInt10 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12031310268949491778801 : Int) * 346996749850000000000 = (12031310268949491778801 : Int) * 346996749850000000000 := rfl
  have hBridge13 : (q11EdgeS000G039082E0U / q11EdgeS000G039082Y) = q11EdgeS000G039082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G039082E0LogK : Int := 3
def q11EdgeS000G039082E0LogDown : Rat := ((794985897645 : Rat) / 1099511627776)
def q11EdgeS000G039082E0LogUp : Rat := ((397492948823 : Rat) / 549755813888)
def q11EdgeS000G039082E0LogY : Rat := ((-304525730131 : Rat) / 1894497525421)
theorem q11EdgeS000G039082E0LogK_exact : logRed q11EdgeS000G039082E0LogArgument = q11EdgeS000G039082E0LogK := by
  have hBridge1 : q11EdgeS000G039082E0LogArgument = N3.frac (144872833532135955675264146695346687112997601) (25045941929481746637651382504050840025000000) := rfl
  have hInt2 : (25045941929481746637651382504050840025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3464291530114372392884324083475139916762401 : Int) * 144872833532135955675264146695346687112997601 + (-20038445012853745692343585466635779538727120 : Int) * 25045941929481746637651382504050840025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G039082E0LogArgument.num = (144872833532135955675264146695346687112997601 : Int) ∧ q11EdgeS000G039082E0LogArgument.den = (25045941929481746637651382504050840025000000 : Nat) := N3.canonical hInt2 (3464291530114372392884324083475139916762401) (-20038445012853745692343585466635779538727120) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144872833532135955675264146695346687112997601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144872833532135955675264146695346687112997601 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144872833532135955675264146695346687112997601 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25045941929481746637651382504050840025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25045941929481746637651382504050840025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25045941929481746637651382504050840025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100183767717926986550605530016203360100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144872833532135955675264146695346687112997601 : Int) * 1 * (100183767717926986550605530016203360100000000 : Int) = (144872833532135955675264146695346687112997601 : Int) * 25045941929481746637651382504050840025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G039082E0LogArgument / pow2z (2 : Int)) = N3.frac (144872833532135955675264146695346687112997601) (100183767717926986550605530016203360100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100183767717926986550605530016203360100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100183767717926986550605530016203360099999999 rfl
  have hInt41 : (4 : Int) * 100183767717926986550605530016203360100000000 < (144872833532135955675264146695346687112997601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33883429724699920823370320021226620938992802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G039082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G039082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G039082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144872833532135955675264146695346687112997601 : Int) - (Nat.log2 25045941929481746637651382504050840025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G039082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G039082E0LogDown_exact : rdn (q11EdgeS000G039082E0LogArgument / pow2z q11EdgeS000G039082E0LogK) = q11EdgeS000G039082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G039082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G039082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082E0LogArgument = N3.frac (144872833532135955675264146695346687112997601) (25045941929481746637651382504050840025000000) := rfl
  have hInt10 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200367535435853973101211060032406720200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144872833532135955675264146695346687112997601 : Int) * 1 * (200367535435853973101211060032406720200000000 : Int) = (144872833532135955675264146695346687112997601 : Int) * 25045941929481746637651382504050840025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082E0LogArgument / pow2z q11EdgeS000G039082E0LogK) = N3.frac (144872833532135955675264146695346687112997601) (200367535435853973101211060032406720200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200367535435853973101211060032406720200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (794985897645 : Int) * 200367535435853973101211060032406720200000000 ≤ (144872833532135955675264146695346687112997601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51563107641108195307447864333600393292965376 rfl
  have hInt18 : (144872833532135955675264146695346687112997601 : Int) * 1099511627776 < ((794985897645 : Int)+1) * 200367535435853973101211060032406720200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148804427794745777793763195698806326907034623 rfl
  have hBridge19 : (rdn (q11EdgeS000G039082E0LogArgument / pow2z q11EdgeS000G039082E0LogK)) = N3.frac (794985897645) 1099511627776 := root129_rdn_cert (794985897645 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082E0LogDown = N3.frac (794985897645) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794985897645 : Int) * 1099511627776 = (794985897645 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G039082E0LogArgument / pow2z q11EdgeS000G039082E0LogK)) = q11EdgeS000G039082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082E0LogUp_exact : rup (q11EdgeS000G039082E0LogArgument / pow2z q11EdgeS000G039082E0LogK) = q11EdgeS000G039082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G039082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G039082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082E0LogArgument = N3.frac (144872833532135955675264146695346687112997601) (25045941929481746637651382504050840025000000) := rfl
  have hInt10 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200367535435853973101211060032406720200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144872833532135955675264146695346687112997601 : Int) * 1 * (200367535435853973101211060032406720200000000 : Int) = (144872833532135955675264146695346687112997601 : Int) * 25045941929481746637651382504050840025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082E0LogArgument / pow2z q11EdgeS000G039082E0LogK) = N3.frac (144872833532135955675264146695346687112997601) (200367535435853973101211060032406720200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200367535435853973101211060032406720200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((794985897646 : Int)-1) * 200367535435853973101211060032406720200000000 < (144872833532135955675264146695346687112997601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51563107641108195307447864333600393292965375 rfl
  have hInt18 : (144872833532135955675264146695346687112997601 : Int) * 1099511627776 ≤ (794985897646 : Int) * 200367535435853973101211060032406720200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148804427794745777793763195698806326907034624 rfl
  have hBridge19 : (rup (q11EdgeS000G039082E0LogArgument / pow2z q11EdgeS000G039082E0LogK)) = N3.frac (794985897646) 1099511627776 := root129_rup_cert (794985897646 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082E0LogUp = N3.frac (397492948823) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794985897646 : Int) * 549755813888 = (397492948823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G039082E0LogArgument / pow2z q11EdgeS000G039082E0LogK)) = q11EdgeS000G039082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082E0LogY_exact : logCoordinate q11EdgeS000G039082E0LogDown = q11EdgeS000G039082E0LogY := by
  have hBridge1 : q11EdgeS000G039082E0LogDown = N3.frac (794985897645) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((794985897645 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-304525730131 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G039082E0LogDown - (1 : Rat)) = N3.frac (-304525730131) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((794985897645 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1894497525421 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G039082E0LogDown + (1 : Rat)) = N3.frac (1894497525421) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-304525730131 : Int) * 1099511627776 * (1894497525421 : Int) = (-304525730131 : Int) * 1099511627776 * (1894497525421 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G039082E0LogDown - (1 : Rat)) / (q11EdgeS000G039082E0LogDown + (1 : Rat))) = N3.frac (-304525730131) (1894497525421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G039082E0LogDown = ((q11EdgeS000G039082E0LogDown - (1 : Rat)) / (q11EdgeS000G039082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G039082E0LogDown = N3.frac (-304525730131) (1894497525421) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G039082E0LogY = N3.frac (-304525730131) (1894497525421) := rfl
  have hInt23 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-304525730131 : Int) * 1894497525421 = (-304525730131 : Int) * 1894497525421 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G039082E0LogDown = q11EdgeS000G039082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G039082E0LogH0 : Rat := ((297391547003569954189271409037736729408899051973095137515924209387704686115223150551745362994377563810278344537201185348187604 : Rat) / 294812315856612245963144498800553915929742472196925091342384768527669575934048920710540149547334064095083020116657353417339495)
def q11EdgeS000G039082E0LogH1 : Rat := ((27812644100422008348092862140935012116169312440572198445717925405469674733239029449098054317329284069 : Rat) / 82140536978437987793413836885367495618754962119557986634671625785463548840008016403614111691932927695)
def q11EdgeS000G039082E0LogH2 : Rat := ((4663404494776234462345539500658276288832748691746447471306747695476913711264 : Rat) / 22885976779842899395584055525776298339151604606767835558775001268141093467895)
def q11EdgeS000G039082E0LogH3 : Rat := ((1301467585859875679576225105712050927010371974986719 : Rat) / 8927079532326377552265296780127356532995587527152133)
def q11EdgeS000G039082E0LogH4 : Rat := ((40314952894895585724994100 : Rat) / 355322966508802961581496859)
def q11EdgeS000G039082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082E0LogP1 : Rat := ((92735920311818641277161 : Rat) / 3589120873826292541227241)
def q11EdgeS000G039082E0LogP2 : Rat := ((8599950916079977241205865694174813793220219921 : Rat) / 12881788646935609743528566782290557767670400472081)
def q11EdgeS000G039082E0LogP3 : Rat := ((797524362839144492744622411061124812078937852069431875230056734524281 : Rat) / 46234296524935150294109203082376360281114352740945122340959598521497158521)
def q11EdgeS000G039082E0LogP4 : Rat := ((73959155758984839753541471601494232711783013240429868623144301922038622156416837519605246241 : Rat) / 165940478744319167259421892697712112361121135595066639666003284415077876444460639199220427660470561)
def q11EdgeS000G039082E0LogP5 : Rat := ((6858670374794600839369811467986514828070625597291111970392759754106200090890768306211644807361442563110288134401801 : Rat) / 595580436073964133258877775354654375615641357973586043115928825308423385725351354970788180903705179990066707306378491752201)
def q11EdgeS000G039082E0LogP6 : Rat := ((636045109321983397108100714328480271789117666034282338427395814293516710723756186606842972004049325341268133890546226813725505391378566961 : Rat) / 2137610175155630514561575917568419408634985807938646402002817085972505089091137843671223303155408378567177458361298093931896450884155461477002907441)
theorem q11EdgeS000G039082E0LogH6_exact : hsum (q11EdgeS000G039082E0LogY ^ 2) 6 0 = q11EdgeS000G039082E0LogH6 := by
  have hBridge1 : q11EdgeS000G039082E0LogY = N3.frac (-304525730131) (1894497525421) := rfl
  have hInt2 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304525730131 : Int) * (-304525730131 : Int) * (3589120873826292541227241 : Int) = (92735920311818641277161 : Int) * 1894497525421 * 1894497525421 := rfl
  have hBridge6 : (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) = N3.frac (92735920311818641277161) (3589120873826292541227241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E0LogY ^ 2) = (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) := pow_two q11EdgeS000G039082E0LogY
  have hBridge8 : (q11EdgeS000G039082E0LogY ^ 2) = N3.frac (92735920311818641277161) (3589120873826292541227241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G039082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G039082E0LogH5_exact : hsum (q11EdgeS000G039082E0LogY ^ 2) 5 1 = q11EdgeS000G039082E0LogH5 := by
  have hBridge1 : q11EdgeS000G039082E0LogY = N3.frac (-304525730131) (1894497525421) := rfl
  have hInt2 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304525730131 : Int) * (-304525730131 : Int) * (3589120873826292541227241 : Int) = (92735920311818641277161 : Int) * 1894497525421 * 1894497525421 := rfl
  have hBridge6 : (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) = N3.frac (92735920311818641277161) (3589120873826292541227241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E0LogY ^ 2) = (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) := pow_two q11EdgeS000G039082E0LogY
  have hBridge8 : (q11EdgeS000G039082E0LogY ^ 2) = N3.frac (92735920311818641277161) (3589120873826292541227241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92735920311818641277161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3589120873826292541227241 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G039082E0LogY ^ 2) * q11EdgeS000G039082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082E0LogY ^ 2) * q11EdgeS000G039082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082E0LogY ^ 2) * q11EdgeS000G039082E0LogH6)) = q11EdgeS000G039082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082E0LogY ^ 2) 5 0 q11EdgeS000G039082E0LogH6 q11EdgeS000G039082E0LogH5 q11EdgeS000G039082E0LogH6_exact hBridge32
theorem q11EdgeS000G039082E0LogH4_exact : hsum (q11EdgeS000G039082E0LogY ^ 2) 4 2 = q11EdgeS000G039082E0LogH4 := by
  have hBridge1 : q11EdgeS000G039082E0LogY = N3.frac (-304525730131) (1894497525421) := rfl
  have hInt2 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304525730131 : Int) * (-304525730131 : Int) * (3589120873826292541227241 : Int) = (92735920311818641277161 : Int) * 1894497525421 * 1894497525421 := rfl
  have hBridge6 : (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) = N3.frac (92735920311818641277161) (3589120873826292541227241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E0LogY ^ 2) = (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) := pow_two q11EdgeS000G039082E0LogY
  have hBridge8 : (q11EdgeS000G039082E0LogY ^ 2) = N3.frac (92735920311818641277161) (3589120873826292541227241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082E0LogH4 = N3.frac (40314952894895585724994100) (355322966508802961581496859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39480329612089217953499651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92735920311818641277161 : Int) * (1 : Int) * (39480329612089217953499651 : Int) = (92735920311818641277161 : Int) * 3589120873826292541227241 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G039082E0LogY ^ 2) * q11EdgeS000G039082E0LogH5) = N3.frac (92735920311818641277161) (39480329612089217953499651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39480329612089217953499651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355322966508802961581496859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39480329612089217953499651 + (92735920311818641277161 : Int) * 9) * (355322966508802961581496859 : Int) = (40314952894895585724994100 : Int) * 9 * 39480329612089217953499651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082E0LogY ^ 2) * q11EdgeS000G039082E0LogH5)) = N3.frac (40314952894895585724994100) (355322966508802961581496859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355322966508802961581496859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355322966508802961581496859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40314952894895585724994100 : Int) * 355322966508802961581496859 = (40314952894895585724994100 : Int) * 355322966508802961581496859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082E0LogY ^ 2) * q11EdgeS000G039082E0LogH5)) = q11EdgeS000G039082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082E0LogY ^ 2) 4 1 q11EdgeS000G039082E0LogH5 q11EdgeS000G039082E0LogH4 q11EdgeS000G039082E0LogH5_exact hBridge32
theorem q11EdgeS000G039082E0LogH3_exact : hsum (q11EdgeS000G039082E0LogY ^ 2) 3 3 = q11EdgeS000G039082E0LogH3 := by
  have hBridge1 : q11EdgeS000G039082E0LogY = N3.frac (-304525730131) (1894497525421) := rfl
  have hInt2 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304525730131 : Int) * (-304525730131 : Int) * (3589120873826292541227241 : Int) = (92735920311818641277161 : Int) * 1894497525421 * 1894497525421 := rfl
  have hBridge6 : (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) = N3.frac (92735920311818641277161) (3589120873826292541227241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E0LogY ^ 2) = (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) := pow_two q11EdgeS000G039082E0LogY
  have hBridge8 : (q11EdgeS000G039082E0LogY ^ 2) = N3.frac (92735920311818641277161) (3589120873826292541227241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082E0LogH3 = N3.frac (1301467585859875679576225105712050927010371974986719) (8927079532326377552265296780127356532995587527152133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082E0LogH4 = N3.frac (40314952894895585724994100) (355322966508802961581496859) := rfl
  have hInt19 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355322966508802961581496859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1275297076046625364609328111446765218999369646736019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92735920311818641277161 : Int) * (40314952894895585724994100 : Int) * (1275297076046625364609328111446765218999369646736019 : Int) = (3738644259035759280985284895040815430143189750100 : Int) * 3589120873826292541227241 * 355322966508802961581496859 := rfl
  have hBridge23 : ((q11EdgeS000G039082E0LogY ^ 2) * q11EdgeS000G039082E0LogH4) = N3.frac (3738644259035759280985284895040815430143189750100) (1275297076046625364609328111446765218999369646736019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1275297076046625364609328111446765218999369646736019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8927079532326377552265296780127356532995587527152133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1275297076046625364609328111446765218999369646736019 + (3738644259035759280985284895040815430143189750100 : Int) * 7) * (8927079532326377552265296780127356532995587527152133 : Int) = (1301467585859875679576225105712050927010371974986719 : Int) * 7 * 1275297076046625364609328111446765218999369646736019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082E0LogY ^ 2) * q11EdgeS000G039082E0LogH4)) = N3.frac (1301467585859875679576225105712050927010371974986719) (8927079532326377552265296780127356532995587527152133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8927079532326377552265296780127356532995587527152133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8927079532326377552265296780127356532995587527152133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1301467585859875679576225105712050927010371974986719 : Int) * 8927079532326377552265296780127356532995587527152133 = (1301467585859875679576225105712050927010371974986719 : Int) * 8927079532326377552265296780127356532995587527152133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082E0LogY ^ 2) * q11EdgeS000G039082E0LogH4)) = q11EdgeS000G039082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082E0LogY ^ 2) 3 2 q11EdgeS000G039082E0LogH4 q11EdgeS000G039082E0LogH3 q11EdgeS000G039082E0LogH4_exact hBridge32
theorem q11EdgeS000G039082E0LogH2_exact : hsum (q11EdgeS000G039082E0LogY ^ 2) 2 4 = q11EdgeS000G039082E0LogH2 := by
  have hBridge1 : q11EdgeS000G039082E0LogY = N3.frac (-304525730131) (1894497525421) := rfl
  have hInt2 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304525730131 : Int) * (-304525730131 : Int) * (3589120873826292541227241 : Int) = (92735920311818641277161 : Int) * 1894497525421 * 1894497525421 := rfl
  have hBridge6 : (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) = N3.frac (92735920311818641277161) (3589120873826292541227241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E0LogY ^ 2) = (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) := pow_two q11EdgeS000G039082E0LogY
  have hBridge8 : (q11EdgeS000G039082E0LogY ^ 2) = N3.frac (92735920311818641277161) (3589120873826292541227241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082E0LogH2 = N3.frac (4663404494776234462345539500658276288832748691746447471306747695476913711264) (22885976779842899395584055525776298339151604606767835558775001268141093467895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082E0LogH3 = N3.frac (1301467585859875679576225105712050927010371974986719) (8927079532326377552265296780127356532995587527152133) := rfl
  have hInt19 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8927079532326377552265296780127356532995587527152133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4577195355968579879116811105155259667830320921353567111755000253628218693579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92735920311818641277161 : Int) * (1301467585859875679576225105712050927010371974986719 : Int) * (4577195355968579879116811105155259667830320921353567111755000253628218693579 : Int) = (17241827761530916645745679100603324200485554078576071910349488369739003537 : Int) * 3589120873826292541227241 * 8927079532326377552265296780127356532995587527152133 := rfl
  have hBridge23 : ((q11EdgeS000G039082E0LogY ^ 2) * q11EdgeS000G039082E0LogH3) = N3.frac (17241827761530916645745679100603324200485554078576071910349488369739003537) (4577195355968579879116811105155259667830320921353567111755000253628218693579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4577195355968579879116811105155259667830320921353567111755000253628218693579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22885976779842899395584055525776298339151604606767835558775001268141093467895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4577195355968579879116811105155259667830320921353567111755000253628218693579 + (17241827761530916645745679100603324200485554078576071910349488369739003537 : Int) * 5) * (22885976779842899395584055525776298339151604606767835558775001268141093467895 : Int) = (4663404494776234462345539500658276288832748691746447471306747695476913711264 : Int) * 5 * 4577195355968579879116811105155259667830320921353567111755000253628218693579 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082E0LogY ^ 2) * q11EdgeS000G039082E0LogH3)) = N3.frac (4663404494776234462345539500658276288832748691746447471306747695476913711264) (22885976779842899395584055525776298339151604606767835558775001268141093467895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22885976779842899395584055525776298339151604606767835558775001268141093467895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22885976779842899395584055525776298339151604606767835558775001268141093467895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4663404494776234462345539500658276288832748691746447471306747695476913711264 : Int) * 22885976779842899395584055525776298339151604606767835558775001268141093467895 = (4663404494776234462345539500658276288832748691746447471306747695476913711264 : Int) * 22885976779842899395584055525776298339151604606767835558775001268141093467895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082E0LogY ^ 2) * q11EdgeS000G039082E0LogH3)) = q11EdgeS000G039082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082E0LogY ^ 2) 2 3 q11EdgeS000G039082E0LogH3 q11EdgeS000G039082E0LogH2 q11EdgeS000G039082E0LogH3_exact hBridge32
theorem q11EdgeS000G039082E0LogH1_exact : hsum (q11EdgeS000G039082E0LogY ^ 2) 1 5 = q11EdgeS000G039082E0LogH1 := by
  have hBridge1 : q11EdgeS000G039082E0LogY = N3.frac (-304525730131) (1894497525421) := rfl
  have hInt2 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304525730131 : Int) * (-304525730131 : Int) * (3589120873826292541227241 : Int) = (92735920311818641277161 : Int) * 1894497525421 * 1894497525421 := rfl
  have hBridge6 : (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) = N3.frac (92735920311818641277161) (3589120873826292541227241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E0LogY ^ 2) = (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) := pow_two q11EdgeS000G039082E0LogY
  have hBridge8 : (q11EdgeS000G039082E0LogY ^ 2) = N3.frac (92735920311818641277161) (3589120873826292541227241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082E0LogH1 = N3.frac (27812644100422008348092862140935012116169312440572198445717925405469674733239029449098054317329284069) (82140536978437987793413836885367495618754962119557986634671625785463548840008016403614111691932927695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082E0LogH2 = N3.frac (4663404494776234462345539500658276288832748691746447471306747695476913711264) (22885976779842899395584055525776298339151604606767835558775001268141093467895) := rfl
  have hInt19 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22885976779842899395584055525776298339151604606767835558775001268141093467895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82140536978437987793413836885367495618754962119557986634671625785463548840008016403614111691932927695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92735920311818641277161 : Int) * (4663404494776234462345539500658276288832748691746447471306747695476913711264 : Int) * (82140536978437987793413836885367495618754962119557986634671625785463548840008016403614111691932927695 : Int) = (432465107609345750288249845812513576584325067386202900827383476981825119903023981226683753351641504 : Int) * 3589120873826292541227241 * 22885976779842899395584055525776298339151604606767835558775001268141093467895 := rfl
  have hBridge23 : ((q11EdgeS000G039082E0LogY ^ 2) * q11EdgeS000G039082E0LogH2) = N3.frac (432465107609345750288249845812513576584325067386202900827383476981825119903023981226683753351641504) (82140536978437987793413836885367495618754962119557986634671625785463548840008016403614111691932927695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82140536978437987793413836885367495618754962119557986634671625785463548840008016403614111691932927695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82140536978437987793413836885367495618754962119557986634671625785463548840008016403614111691932927695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82140536978437987793413836885367495618754962119557986634671625785463548840008016403614111691932927695 + (432465107609345750288249845812513576584325067386202900827383476981825119903023981226683753351641504 : Int) * 3) * (82140536978437987793413836885367495618754962119557986634671625785463548840008016403614111691932927695 : Int) = (27812644100422008348092862140935012116169312440572198445717925405469674733239029449098054317329284069 : Int) * 3 * 82140536978437987793413836885367495618754962119557986634671625785463548840008016403614111691932927695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082E0LogY ^ 2) * q11EdgeS000G039082E0LogH2)) = N3.frac (27812644100422008348092862140935012116169312440572198445717925405469674733239029449098054317329284069) (82140536978437987793413836885367495618754962119557986634671625785463548840008016403614111691932927695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82140536978437987793413836885367495618754962119557986634671625785463548840008016403614111691932927695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82140536978437987793413836885367495618754962119557986634671625785463548840008016403614111691932927695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27812644100422008348092862140935012116169312440572198445717925405469674733239029449098054317329284069 : Int) * 82140536978437987793413836885367495618754962119557986634671625785463548840008016403614111691932927695 = (27812644100422008348092862140935012116169312440572198445717925405469674733239029449098054317329284069 : Int) * 82140536978437987793413836885367495618754962119557986634671625785463548840008016403614111691932927695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082E0LogY ^ 2) * q11EdgeS000G039082E0LogH2)) = q11EdgeS000G039082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082E0LogY ^ 2) 1 4 q11EdgeS000G039082E0LogH2 q11EdgeS000G039082E0LogH1 q11EdgeS000G039082E0LogH2_exact hBridge32
theorem q11EdgeS000G039082E0LogH0_exact : hsum (q11EdgeS000G039082E0LogY ^ 2) 0 6 = q11EdgeS000G039082E0LogH0 := by
  have hBridge1 : q11EdgeS000G039082E0LogY = N3.frac (-304525730131) (1894497525421) := rfl
  have hInt2 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304525730131 : Int) * (-304525730131 : Int) * (3589120873826292541227241 : Int) = (92735920311818641277161 : Int) * 1894497525421 * 1894497525421 := rfl
  have hBridge6 : (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) = N3.frac (92735920311818641277161) (3589120873826292541227241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E0LogY ^ 2) = (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) := pow_two q11EdgeS000G039082E0LogY
  have hBridge8 : (q11EdgeS000G039082E0LogY ^ 2) = N3.frac (92735920311818641277161) (3589120873826292541227241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082E0LogH0 = N3.frac (297391547003569954189271409037736729408899051973095137515924209387704686115223150551745362994377563810278344537201185348187604) (294812315856612245963144498800553915929742472196925091342384768527669575934048920710540149547334064095083020116657353417339495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082E0LogH1 = N3.frac (27812644100422008348092862140935012116169312440572198445717925405469674733239029449098054317329284069) (82140536978437987793413836885367495618754962119557986634671625785463548840008016403614111691932927695) := rfl
  have hInt19 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82140536978437987793413836885367495618754962119557986634671625785463548840008016403614111691932927695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (294812315856612245963144498800553915929742472196925091342384768527669575934048920710540149547334064095083020116657353417339495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92735920311818641277161 : Int) * (27812644100422008348092862140935012116169312440572198445717925405469674733239029449098054317329284069 : Int) * (294812315856612245963144498800553915929742472196925091342384768527669575934048920710540149547334064095083020116657353417339495 : Int) = (2579231146957708226126910237182813479156579776170046173539440860035110181174229841205213447043499715195324420543831930848109 : Int) * 3589120873826292541227241 * 82140536978437987793413836885367495618754962119557986634671625785463548840008016403614111691932927695 := rfl
  have hBridge23 : ((q11EdgeS000G039082E0LogY ^ 2) * q11EdgeS000G039082E0LogH1) = N3.frac (2579231146957708226126910237182813479156579776170046173539440860035110181174229841205213447043499715195324420543831930848109) (294812315856612245963144498800553915929742472196925091342384768527669575934048920710540149547334064095083020116657353417339495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (294812315856612245963144498800553915929742472196925091342384768527669575934048920710540149547334064095083020116657353417339495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (294812315856612245963144498800553915929742472196925091342384768527669575934048920710540149547334064095083020116657353417339495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 294812315856612245963144498800553915929742472196925091342384768527669575934048920710540149547334064095083020116657353417339495 + (2579231146957708226126910237182813479156579776170046173539440860035110181174229841205213447043499715195324420543831930848109 : Int) * 1) * (294812315856612245963144498800553915929742472196925091342384768527669575934048920710540149547334064095083020116657353417339495 : Int) = (297391547003569954189271409037736729408899051973095137515924209387704686115223150551745362994377563810278344537201185348187604 : Int) * 1 * 294812315856612245963144498800553915929742472196925091342384768527669575934048920710540149547334064095083020116657353417339495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082E0LogY ^ 2) * q11EdgeS000G039082E0LogH1)) = N3.frac (297391547003569954189271409037736729408899051973095137515924209387704686115223150551745362994377563810278344537201185348187604) (294812315856612245963144498800553915929742472196925091342384768527669575934048920710540149547334064095083020116657353417339495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (294812315856612245963144498800553915929742472196925091342384768527669575934048920710540149547334064095083020116657353417339495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (294812315856612245963144498800553915929742472196925091342384768527669575934048920710540149547334064095083020116657353417339495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (297391547003569954189271409037736729408899051973095137515924209387704686115223150551745362994377563810278344537201185348187604 : Int) * 294812315856612245963144498800553915929742472196925091342384768527669575934048920710540149547334064095083020116657353417339495 = (297391547003569954189271409037736729408899051973095137515924209387704686115223150551745362994377563810278344537201185348187604 : Int) * 294812315856612245963144498800553915929742472196925091342384768527669575934048920710540149547334064095083020116657353417339495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082E0LogY ^ 2) * q11EdgeS000G039082E0LogH1)) = q11EdgeS000G039082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082E0LogY ^ 2) 0 5 q11EdgeS000G039082E0LogH1 q11EdgeS000G039082E0LogH0 q11EdgeS000G039082E0LogH1_exact hBridge32
theorem q11EdgeS000G039082E0LogP0_exact : (q11EdgeS000G039082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G039082E0LogP0 := by
  have hBridge1 : q11EdgeS000G039082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G039082E0LogP1_exact : (q11EdgeS000G039082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G039082E0LogP1 := by
  have hBridge1 : q11EdgeS000G039082E0LogP1 = N3.frac (92735920311818641277161) (3589120873826292541227241) := rfl
  have hBridge2 : q11EdgeS000G039082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082E0LogY = N3.frac (-304525730131) (1894497525421) := rfl
  have hInt4 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304525730131 : Int) * (-304525730131 : Int) * (3589120873826292541227241 : Int) = (92735920311818641277161 : Int) * 1894497525421 * 1894497525421 := rfl
  have hBridge8 : (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) = N3.frac (92735920311818641277161) (3589120873826292541227241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E0LogY ^ 2) = (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) := pow_two q11EdgeS000G039082E0LogY
  have hBridge10 : (q11EdgeS000G039082E0LogY ^ 2) = N3.frac (92735920311818641277161) (3589120873826292541227241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92735920311818641277161 : Int) * (3589120873826292541227241 : Int) = (92735920311818641277161 : Int) * 1 * 3589120873826292541227241 := rfl
  have hBridge15 : (q11EdgeS000G039082E0LogP0 * (q11EdgeS000G039082E0LogY ^ 2)) = N3.frac (92735920311818641277161) (3589120873826292541227241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92735920311818641277161 : Int) * 3589120873826292541227241 = (92735920311818641277161 : Int) * 3589120873826292541227241 := rfl
  have hBridge19 : (q11EdgeS000G039082E0LogP0 * (q11EdgeS000G039082E0LogY ^ 2)) = q11EdgeS000G039082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E0LogY ^ 2) 0 q11EdgeS000G039082E0LogP0 q11EdgeS000G039082E0LogP1 q11EdgeS000G039082E0LogP0_exact hBridge19
theorem q11EdgeS000G039082E0LogP2_exact : (q11EdgeS000G039082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G039082E0LogP2 := by
  have hBridge1 : q11EdgeS000G039082E0LogP2 = N3.frac (8599950916079977241205865694174813793220219921) (12881788646935609743528566782290557767670400472081) := rfl
  have hBridge2 : q11EdgeS000G039082E0LogP1 = N3.frac (92735920311818641277161) (3589120873826292541227241) := rfl
  have hBridge3 : q11EdgeS000G039082E0LogY = N3.frac (-304525730131) (1894497525421) := rfl
  have hInt4 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304525730131 : Int) * (-304525730131 : Int) * (3589120873826292541227241 : Int) = (92735920311818641277161 : Int) * 1894497525421 * 1894497525421 := rfl
  have hBridge8 : (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) = N3.frac (92735920311818641277161) (3589120873826292541227241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E0LogY ^ 2) = (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) := pow_two q11EdgeS000G039082E0LogY
  have hBridge10 : (q11EdgeS000G039082E0LogY ^ 2) = N3.frac (92735920311818641277161) (3589120873826292541227241) := hBridge9.trans hBridge8
  have hInt11 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12881788646935609743528566782290557767670400472081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92735920311818641277161 : Int) * (92735920311818641277161 : Int) * (12881788646935609743528566782290557767670400472081 : Int) = (8599950916079977241205865694174813793220219921 : Int) * 3589120873826292541227241 * 3589120873826292541227241 := rfl
  have hBridge15 : (q11EdgeS000G039082E0LogP1 * (q11EdgeS000G039082E0LogY ^ 2)) = N3.frac (8599950916079977241205865694174813793220219921) (12881788646935609743528566782290557767670400472081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12881788646935609743528566782290557767670400472081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12881788646935609743528566782290557767670400472081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8599950916079977241205865694174813793220219921 : Int) * 12881788646935609743528566782290557767670400472081 = (8599950916079977241205865694174813793220219921 : Int) * 12881788646935609743528566782290557767670400472081 := rfl
  have hBridge19 : (q11EdgeS000G039082E0LogP1 * (q11EdgeS000G039082E0LogY ^ 2)) = q11EdgeS000G039082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E0LogY ^ 2) 1 q11EdgeS000G039082E0LogP1 q11EdgeS000G039082E0LogP2 q11EdgeS000G039082E0LogP1_exact hBridge19
theorem q11EdgeS000G039082E0LogP3_exact : (q11EdgeS000G039082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G039082E0LogP3 := by
  have hBridge1 : q11EdgeS000G039082E0LogP3 = N3.frac (797524362839144492744622411061124812078937852069431875230056734524281) (46234296524935150294109203082376360281114352740945122340959598521497158521) := rfl
  have hBridge2 : q11EdgeS000G039082E0LogP2 = N3.frac (8599950916079977241205865694174813793220219921) (12881788646935609743528566782290557767670400472081) := rfl
  have hBridge3 : q11EdgeS000G039082E0LogY = N3.frac (-304525730131) (1894497525421) := rfl
  have hInt4 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304525730131 : Int) * (-304525730131 : Int) * (3589120873826292541227241 : Int) = (92735920311818641277161 : Int) * 1894497525421 * 1894497525421 := rfl
  have hBridge8 : (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) = N3.frac (92735920311818641277161) (3589120873826292541227241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E0LogY ^ 2) = (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) := pow_two q11EdgeS000G039082E0LogY
  have hBridge10 : (q11EdgeS000G039082E0LogY ^ 2) = N3.frac (92735920311818641277161) (3589120873826292541227241) := hBridge9.trans hBridge8
  have hInt11 : (12881788646935609743528566782290557767670400472081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46234296524935150294109203082376360281114352740945122340959598521497158521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8599950916079977241205865694174813793220219921 : Int) * (92735920311818641277161 : Int) * (46234296524935150294109203082376360281114352740945122340959598521497158521 : Int) = (797524362839144492744622411061124812078937852069431875230056734524281 : Int) * 12881788646935609743528566782290557767670400472081 * 3589120873826292541227241 := rfl
  have hBridge15 : (q11EdgeS000G039082E0LogP2 * (q11EdgeS000G039082E0LogY ^ 2)) = N3.frac (797524362839144492744622411061124812078937852069431875230056734524281) (46234296524935150294109203082376360281114352740945122340959598521497158521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46234296524935150294109203082376360281114352740945122340959598521497158521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46234296524935150294109203082376360281114352740945122340959598521497158521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (797524362839144492744622411061124812078937852069431875230056734524281 : Int) * 46234296524935150294109203082376360281114352740945122340959598521497158521 = (797524362839144492744622411061124812078937852069431875230056734524281 : Int) * 46234296524935150294109203082376360281114352740945122340959598521497158521 := rfl
  have hBridge19 : (q11EdgeS000G039082E0LogP2 * (q11EdgeS000G039082E0LogY ^ 2)) = q11EdgeS000G039082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E0LogY ^ 2) 2 q11EdgeS000G039082E0LogP2 q11EdgeS000G039082E0LogP3 q11EdgeS000G039082E0LogP2_exact hBridge19
theorem q11EdgeS000G039082E0LogP4_exact : (q11EdgeS000G039082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G039082E0LogP4 := by
  have hBridge1 : q11EdgeS000G039082E0LogP4 = N3.frac (73959155758984839753541471601494232711783013240429868623144301922038622156416837519605246241) (165940478744319167259421892697712112361121135595066639666003284415077876444460639199220427660470561) := rfl
  have hBridge2 : q11EdgeS000G039082E0LogP3 = N3.frac (797524362839144492744622411061124812078937852069431875230056734524281) (46234296524935150294109203082376360281114352740945122340959598521497158521) := rfl
  have hBridge3 : q11EdgeS000G039082E0LogY = N3.frac (-304525730131) (1894497525421) := rfl
  have hInt4 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304525730131 : Int) * (-304525730131 : Int) * (3589120873826292541227241 : Int) = (92735920311818641277161 : Int) * 1894497525421 * 1894497525421 := rfl
  have hBridge8 : (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) = N3.frac (92735920311818641277161) (3589120873826292541227241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E0LogY ^ 2) = (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) := pow_two q11EdgeS000G039082E0LogY
  have hBridge10 : (q11EdgeS000G039082E0LogY ^ 2) = N3.frac (92735920311818641277161) (3589120873826292541227241) := hBridge9.trans hBridge8
  have hInt11 : (46234296524935150294109203082376360281114352740945122340959598521497158521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165940478744319167259421892697712112361121135595066639666003284415077876444460639199220427660470561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (797524362839144492744622411061124812078937852069431875230056734524281 : Int) * (92735920311818641277161 : Int) * (165940478744319167259421892697712112361121135595066639666003284415077876444460639199220427660470561 : Int) = (73959155758984839753541471601494232711783013240429868623144301922038622156416837519605246241 : Int) * 46234296524935150294109203082376360281114352740945122340959598521497158521 * 3589120873826292541227241 := rfl
  have hBridge15 : (q11EdgeS000G039082E0LogP3 * (q11EdgeS000G039082E0LogY ^ 2)) = N3.frac (73959155758984839753541471601494232711783013240429868623144301922038622156416837519605246241) (165940478744319167259421892697712112361121135595066639666003284415077876444460639199220427660470561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165940478744319167259421892697712112361121135595066639666003284415077876444460639199220427660470561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165940478744319167259421892697712112361121135595066639666003284415077876444460639199220427660470561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73959155758984839753541471601494232711783013240429868623144301922038622156416837519605246241 : Int) * 165940478744319167259421892697712112361121135595066639666003284415077876444460639199220427660470561 = (73959155758984839753541471601494232711783013240429868623144301922038622156416837519605246241 : Int) * 165940478744319167259421892697712112361121135595066639666003284415077876444460639199220427660470561 := rfl
  have hBridge19 : (q11EdgeS000G039082E0LogP3 * (q11EdgeS000G039082E0LogY ^ 2)) = q11EdgeS000G039082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E0LogY ^ 2) 3 q11EdgeS000G039082E0LogP3 q11EdgeS000G039082E0LogP4 q11EdgeS000G039082E0LogP3_exact hBridge19
theorem q11EdgeS000G039082E0LogP5_exact : (q11EdgeS000G039082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G039082E0LogP5 := by
  have hBridge1 : q11EdgeS000G039082E0LogP5 = N3.frac (6858670374794600839369811467986514828070625597291111970392759754106200090890768306211644807361442563110288134401801) (595580436073964133258877775354654375615641357973586043115928825308423385725351354970788180903705179990066707306378491752201) := rfl
  have hBridge2 : q11EdgeS000G039082E0LogP4 = N3.frac (73959155758984839753541471601494232711783013240429868623144301922038622156416837519605246241) (165940478744319167259421892697712112361121135595066639666003284415077876444460639199220427660470561) := rfl
  have hBridge3 : q11EdgeS000G039082E0LogY = N3.frac (-304525730131) (1894497525421) := rfl
  have hInt4 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304525730131 : Int) * (-304525730131 : Int) * (3589120873826292541227241 : Int) = (92735920311818641277161 : Int) * 1894497525421 * 1894497525421 := rfl
  have hBridge8 : (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) = N3.frac (92735920311818641277161) (3589120873826292541227241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E0LogY ^ 2) = (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) := pow_two q11EdgeS000G039082E0LogY
  have hBridge10 : (q11EdgeS000G039082E0LogY ^ 2) = N3.frac (92735920311818641277161) (3589120873826292541227241) := hBridge9.trans hBridge8
  have hInt11 : (165940478744319167259421892697712112361121135595066639666003284415077876444460639199220427660470561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595580436073964133258877775354654375615641357973586043115928825308423385725351354970788180903705179990066707306378491752201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73959155758984839753541471601494232711783013240429868623144301922038622156416837519605246241 : Int) * (92735920311818641277161 : Int) * (595580436073964133258877775354654375615641357973586043115928825308423385725351354970788180903705179990066707306378491752201 : Int) = (6858670374794600839369811467986514828070625597291111970392759754106200090890768306211644807361442563110288134401801 : Int) * 165940478744319167259421892697712112361121135595066639666003284415077876444460639199220427660470561 * 3589120873826292541227241 := rfl
  have hBridge15 : (q11EdgeS000G039082E0LogP4 * (q11EdgeS000G039082E0LogY ^ 2)) = N3.frac (6858670374794600839369811467986514828070625597291111970392759754106200090890768306211644807361442563110288134401801) (595580436073964133258877775354654375615641357973586043115928825308423385725351354970788180903705179990066707306378491752201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595580436073964133258877775354654375615641357973586043115928825308423385725351354970788180903705179990066707306378491752201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595580436073964133258877775354654375615641357973586043115928825308423385725351354970788180903705179990066707306378491752201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6858670374794600839369811467986514828070625597291111970392759754106200090890768306211644807361442563110288134401801 : Int) * 595580436073964133258877775354654375615641357973586043115928825308423385725351354970788180903705179990066707306378491752201 = (6858670374794600839369811467986514828070625597291111970392759754106200090890768306211644807361442563110288134401801 : Int) * 595580436073964133258877775354654375615641357973586043115928825308423385725351354970788180903705179990066707306378491752201 := rfl
  have hBridge19 : (q11EdgeS000G039082E0LogP4 * (q11EdgeS000G039082E0LogY ^ 2)) = q11EdgeS000G039082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E0LogY ^ 2) 4 q11EdgeS000G039082E0LogP4 q11EdgeS000G039082E0LogP5 q11EdgeS000G039082E0LogP4_exact hBridge19
theorem q11EdgeS000G039082E0LogP6_exact : (q11EdgeS000G039082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G039082E0LogP6 := by
  have hBridge1 : q11EdgeS000G039082E0LogP6 = N3.frac (636045109321983397108100714328480271789117666034282338427395814293516710723756186606842972004049325341268133890546226813725505391378566961) (2137610175155630514561575917568419408634985807938646402002817085972505089091137843671223303155408378567177458361298093931896450884155461477002907441) := rfl
  have hBridge2 : q11EdgeS000G039082E0LogP5 = N3.frac (6858670374794600839369811467986514828070625597291111970392759754106200090890768306211644807361442563110288134401801) (595580436073964133258877775354654375615641357973586043115928825308423385725351354970788180903705179990066707306378491752201) := rfl
  have hBridge3 : q11EdgeS000G039082E0LogY = N3.frac (-304525730131) (1894497525421) := rfl
  have hInt4 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304525730131 : Int) * (-304525730131 : Int) * (3589120873826292541227241 : Int) = (92735920311818641277161 : Int) * 1894497525421 * 1894497525421 := rfl
  have hBridge8 : (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) = N3.frac (92735920311818641277161) (3589120873826292541227241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E0LogY ^ 2) = (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) := pow_two q11EdgeS000G039082E0LogY
  have hBridge10 : (q11EdgeS000G039082E0LogY ^ 2) = N3.frac (92735920311818641277161) (3589120873826292541227241) := hBridge9.trans hBridge8
  have hInt11 : (595580436073964133258877775354654375615641357973586043115928825308423385725351354970788180903705179990066707306378491752201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2137610175155630514561575917568419408634985807938646402002817085972505089091137843671223303155408378567177458361298093931896450884155461477002907441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6858670374794600839369811467986514828070625597291111970392759754106200090890768306211644807361442563110288134401801 : Int) * (92735920311818641277161 : Int) * (2137610175155630514561575917568419408634985807938646402002817085972505089091137843671223303155408378567177458361298093931896450884155461477002907441 : Int) = (636045109321983397108100714328480271789117666034282338427395814293516710723756186606842972004049325341268133890546226813725505391378566961 : Int) * 595580436073964133258877775354654375615641357973586043115928825308423385725351354970788180903705179990066707306378491752201 * 3589120873826292541227241 := rfl
  have hBridge15 : (q11EdgeS000G039082E0LogP5 * (q11EdgeS000G039082E0LogY ^ 2)) = N3.frac (636045109321983397108100714328480271789117666034282338427395814293516710723756186606842972004049325341268133890546226813725505391378566961) (2137610175155630514561575917568419408634985807938646402002817085972505089091137843671223303155408378567177458361298093931896450884155461477002907441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2137610175155630514561575917568419408634985807938646402002817085972505089091137843671223303155408378567177458361298093931896450884155461477002907441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2137610175155630514561575917568419408634985807938646402002817085972505089091137843671223303155408378567177458361298093931896450884155461477002907441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (636045109321983397108100714328480271789117666034282338427395814293516710723756186606842972004049325341268133890546226813725505391378566961 : Int) * 2137610175155630514561575917568419408634985807938646402002817085972505089091137843671223303155408378567177458361298093931896450884155461477002907441 = (636045109321983397108100714328480271789117666034282338427395814293516710723756186606842972004049325341268133890546226813725505391378566961 : Int) * 2137610175155630514561575917568419408634985807938646402002817085972505089091137843671223303155408378567177458361298093931896450884155461477002907441 := rfl
  have hBridge19 : (q11EdgeS000G039082E0LogP5 * (q11EdgeS000G039082E0LogY ^ 2)) = q11EdgeS000G039082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E0LogY ^ 2) 5 q11EdgeS000G039082E0LogP5 q11EdgeS000G039082E0LogP6 q11EdgeS000G039082E0LogP5_exact hBridge19
def q11EdgeS000G039082E0LogPositive : QI := ⟨((1929801821167 : Rat) / 1099511627776), ((1929801821385 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G039082E0LogPositive_exact : logPos q11EdgeS000G039082E0LogArgument q11EdgeS000G039082E0LogK = q11EdgeS000G039082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G039082E0LogArgument q11EdgeS000G039082E0LogK q11EdgeS000G039082E0LogDown q11EdgeS000G039082E0LogUp q11EdgeS000G039082E0LogY q11EdgeS000G039082E0LogH0 q11EdgeS000G039082E0LogP6 q11EdgeS000G039082E0LogPositive
    q11EdgeS000G039082E0LogDown_exact q11EdgeS000G039082E0LogUp_exact q11EdgeS000G039082E0LogY_exact q11EdgeS000G039082E0LogH0_exact q11EdgeS000G039082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082E0LogDown = N3.frac (794985897645) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G039082E0LogUp = N3.frac (397492948823) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G039082E0LogY = N3.frac (-304525730131) (1894497525421) := rfl
  have hBridge7 : q11EdgeS000G039082E0LogH0 = N3.frac (297391547003569954189271409037736729408899051973095137515924209387704686115223150551745362994377563810278344537201185348187604) (294812315856612245963144498800553915929742472196925091342384768527669575934048920710540149547334064095083020116657353417339495) := rfl
  have hBridge8 : q11EdgeS000G039082E0LogP6 = N3.frac (636045109321983397108100714328480271789117666034282338427395814293516710723756186606842972004049325341268133890546226813725505391378566961) (2137610175155630514561575917568419408634985807938646402002817085972505089091137843671223303155408378567177458361298093931896450884155461477002907441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (794985897645 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794985897644 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G039082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1894497525421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1894497525420 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-304525730131 : Int) * 1 < (0 : Int) * 1894497525421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304525730130 rfl
  have hBridge16 : q11EdgeS000G039082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G039082E0LogY) = N3.frac (304525730131) (1894497525421) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-304525730131) (1894497525421))
  have hInt18 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (294812315856612245963144498800553915929742472196925091342384768527669575934048920710540149547334064095083020116657353417339495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (558521202853986139837502249745498696352988386070877478953452335028511893175004134983274150349691657735753787264562518791312711150949802395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-304525730131 : Int) * (297391547003569954189271409037736729408899051973095137515924209387704686115223150551745362994377563810278344537201185348187604 : Int) * (558521202853986139837502249745498696352988386070877478953452335028511893175004134983274150349691657735753787264562518791312711150949802395 : Int) = (-90563377986049745563022098004139929655000963850980512919962669503049693993448507915764392162256456067210055232529166259395489565663496124 : Int) * 1894497525421 * 294812315856612245963144498800553915929742472196925091342384768527669575934048920710540149547334064095083020116657353417339495 := rfl
  have hBridge22 : (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogH0) = N3.frac (-90563377986049745563022098004139929655000963850980512919962669503049693993448507915764392162256456067210055232529166259395489565663496124) (558521202853986139837502249745498696352988386070877478953452335028511893175004134983274150349691657735753787264562518791312711150949802395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (558521202853986139837502249745498696352988386070877478953452335028511893175004134983274150349691657735753787264562518791312711150949802395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (558521202853986139837502249745498696352988386070877478953452335028511893175004134983274150349691657735753787264562518791312711150949802395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-90563377986049745563022098004139929655000963850980512919962669503049693993448507915764392162256456067210055232529166259395489565663496124 : Int) * (558521202853986139837502249745498696352988386070877478953452335028511893175004134983274150349691657735753787264562518791312711150949802395 : Int) = (-181126755972099491126044196008279859310001927701961025839925339006099387986897015831528784324512912134420110465058332518790979131326992248 : Int) * 1 * 558521202853986139837502249745498696352988386070877478953452335028511893175004134983274150349691657735753787264562518791312711150949802395 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogH0)) = N3.frac (-181126755972099491126044196008279859310001927701961025839925339006099387986897015831528784324512912134420110465058332518790979131326992248) (558521202853986139837502249745498696352988386070877478953452335028511893175004134983274150349691657735753787264562518791312711150949802395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2137610175155630514561575917568419408634985807938646402002817085972505089091137843671223303155408378567177458361298093931896450884155461477002907441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4049697187147092383391902482563398049117248812585219985586662147645809102527489786776338493735830874188207668478051504711301842301644989305644301846596807557661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304525730131 : Int) * (636045109321983397108100714328480271789117666034282338427395814293516710723756186606842972004049325341268133890546226813725505391378566961 : Int) * (4049697187147092383391902482563398049117248812585219985586662147645809102527489786776338493735830874188207668478051504711301842301644989305644301846596807557661 : Int) = (193692101312528708373404083965563108134210378909360448386200748680666462272801370173277139490399113088087639218462455358856889261526535016422998801891 : Int) * 1894497525421 * 2137610175155630514561575917568419408634985807938646402002817085972505089091137843671223303155408378567177458361298093931896450884155461477002907441 := rfl
  have hBridge32 : ((-q11EdgeS000G039082E0LogY) * q11EdgeS000G039082E0LogP6) = N3.frac (193692101312528708373404083965563108134210378909360448386200748680666462272801370173277139490399113088087639218462455358856889261526535016422998801891) (4049697187147092383391902482563398049117248812585219985586662147645809102527489786776338493735830874188207668478051504711301842301644989305644301846596807557661) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1894497525421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-304525730131 : Int) * (-304525730131 : Int) * (3589120873826292541227241 : Int) = (92735920311818641277161 : Int) * 1894497525421 * 1894497525421 := rfl
  have hBridge37 : (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) = N3.frac (92735920311818641277161) (3589120873826292541227241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G039082E0LogY ^ 2) = (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogY) := pow_two q11EdgeS000G039082E0LogY
  have hBridge39 : (q11EdgeS000G039082E0LogY ^ 2) = N3.frac (92735920311818641277161) (3589120873826292541227241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3589120873826292541227241 - (92735920311818641277161 : Int) * 1) * (3589120873826292541227241 : Int) = (3496384953514473899950080 : Int) * 1 * 3589120873826292541227241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G039082E0LogY ^ 2)) = N3.frac (3496384953514473899950080) (3589120873826292541227241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4049697187147092383391902482563398049117248812585219985586662147645809102527489786776338493735830874188207668478051504711301842301644989305644301846596807557661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3589120873826292541227241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3945060868439358337041407540556533094938095311297602476028431847238578074334336641579404226444842183390187428832123704342073721539311467554629627144908235079680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3496384953514473899950080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (193692101312528708373404083965563108134210378909360448386200748680666462272801370173277139490399113088087639218462455358856889261526535016422998801891 : Int) * 3589120873826292541227241 * (3945060868439358337041407540556533094938095311297602476028431847238578074334336641579404226444842183390187428832123704342073721539311467554629627144908235079680 : Int) = (193692101312528708373404083965563108134210378909360448386200748680666462272801370173277139490399113088087639218462455358856889261526535016422998801891 : Int) * 4049697187147092383391902482563398049117248812585219985586662147645809102527489786776338493735830874188207668478051504711301842301644989305644301846596807557661 * (3496384953514473899950080 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G039082E0LogY) * q11EdgeS000G039082E0LogP6) / ((1 : Rat) - (q11EdgeS000G039082E0LogY ^ 2))) = N3.frac (193692101312528708373404083965563108134210378909360448386200748680666462272801370173277139490399113088087639218462455358856889261526535016422998801891) (3945060868439358337041407540556533094938095311297602476028431847238578074334336641579404226444842183390187428832123704342073721539311467554629627144908235079680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3945060868439358337041407540556533094938095311297602476028431847238578074334336641579404226444842183390187428832123704342073721539311467554629627144908235079680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1972530434219679168520703770278266547469047655648801238014215923619289037167168320789702113222421091695093714416061852171036860769655733777314813572454117539840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (193692101312528708373404083965563108134210378909360448386200748680666462272801370173277139490399113088087639218462455358856889261526535016422998801891 : Int) * (1972530434219679168520703770278266547469047655648801238014215923619289037167168320789702113222421091695093714416061852171036860769655733777314813572454117539840 : Int) = (193692101312528708373404083965563108134210378909360448386200748680666462272801370173277139490399113088087639218462455358856889261526535016422998801891 : Int) * 1 * 3945060868439358337041407540556533094938095311297602476028431847238578074334336641579404226444842183390187428832123704342073721539311467554629627144908235079680 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G039082E0LogY) * q11EdgeS000G039082E0LogP6) / ((1 : Rat) - (q11EdgeS000G039082E0LogY ^ 2)))) = N3.frac (193692101312528708373404083965563108134210378909360448386200748680666462272801370173277139490399113088087639218462455358856889261526535016422998801891) (1972530434219679168520703770278266547469047655648801238014215923619289037167168320789702113222421091695093714416061852171036860769655733777314813572454117539840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G039082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G039082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G039082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G039082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((397492948823 : Int) * 1099511627776 - (794985897645 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G039082E0LogUp - q11EdgeS000G039082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (794985897645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (794985897645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (794985897645 : Int) = (1 : Int) * 1099511627776 * (794985897645 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G039082E0LogUp - q11EdgeS000G039082E0LogDown) / q11EdgeS000G039082E0LogDown) = N3.frac (1) (794985897645) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (558521202853986139837502249745498696352988386070877478953452335028511893175004134983274150349691657735753787264562518791312711150949802395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1972530434219679168520703770278266547469047655648801238014215923619289037167168320789702113222421091695093714416061852171036860769655733777314813572454117539840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21697834776416470853727741473060932022159524212136813618156375159812179408838851528686723245446632008646030858576680373881405468466213071550462949296995292938240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-181126755972099491126044196008279859310001927701961025839925339006099387986897015831528784324512912134420110465058332518790979131326992248 : Int) * 1972530434219679168520703770278266547469047655648801238014215923619289037167168320789702113222421091695093714416061852171036860769655733777314813572454117539840 - (193692101312528708373404083965563108134210378909360448386200748680666462272801370173277139490399113088087639218462455358856889261526535016422998801891 : Int) * 558521202853986139837502249745498696352988386070877478953452335028511893175004134983274150349691657735753787264562518791312711150949802395) * (21697834776416470853727741473060932022159524212136813618156375159812179408838851528686723245446632008646030858576680373881405468466213071550462949296995292938240 : Int) = (-7036542938349907971352598259505628323623191385743703829277962402529709855901294310734232846167289341554153512894525586754314690402228148297116424545791695120577 : Int) * 558521202853986139837502249745498696352988386070877478953452335028511893175004134983274150349691657735753787264562518791312711150949802395 * 1972530434219679168520703770278266547469047655648801238014215923619289037167168320789702113222421091695093714416061852171036860769655733777314813572454117539840 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082E0LogY) * q11EdgeS000G039082E0LogP6) / ((1 : Rat) - (q11EdgeS000G039082E0LogY ^ 2))))) = N3.frac (-7036542938349907971352598259505628323623191385743703829277962402529709855901294310734232846167289341554153512894525586754314690402228148297116424545791695120577) (21697834776416470853727741473060932022159524212136813618156375159812179408838851528686723245446632008646030858576680373881405468466213071550462949296995292938240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G039082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21697834776416470853727741473060932022159524212136813618156375159812179408838851528686723245446632008646030858576680373881405468466213071550462949296995292938240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2069266774789473615048193118387311174598648472989732133689534679394929829486737397068664860291159821381190381868045842540875002714749629168554587297153024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7036542938349907971352598259505628323623191385743703829277962402529709855901294310734232846167289341554153512894525586754314690402228148297116424545791695120577 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 21697834776416470853727741473060932022159524212136813618156375159812179408838851528686723245446632008646030858576680373881405468466213071550462949296995292938240) * (2069266774789473615048193118387311174598648472989732133689534679394929829486737397068664860291159821381190381868045842540875002714749629168554587297153024000000000000000000000 : Int) = (3631862264655677441097881562222985431232508146413508742146440130717560476172194251248512431017139931517832241046638752269874501689031590469871233246995537035061754826325040399 : Int) * 21697834776416470853727741473060932022159524212136813618156375159812179408838851528686723245446632008646030858576680373881405468466213071550462949296995292938240 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082E0LogY) * q11EdgeS000G039082E0LogP6) / ((1 : Rat) - (q11EdgeS000G039082E0LogY ^ 2))))) + ((q11EdgeS000G039082E0LogK : Rat) * L2.lo)) = N3.frac (3631862264655677441097881562222985431232508146413508742146440130717560476172194251248512431017139931517832241046638752269874501689031590469871233246995537035061754826325040399) (2069266774789473615048193118387311174598648472989732133689534679394929829486737397068664860291159821381190381868045842540875002714749629168554587297153024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (558521202853986139837502249745498696352988386070877478953452335028511893175004134983274150349691657735753787264562518791312711150949802395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1972530434219679168520703770278266547469047655648801238014215923619289037167168320789702113222421091695093714416061852171036860769655733777314813572454117539840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4339566955283294170745548294612186404431904842427362723631275031962435881767770305737344649089326401729206171715336074776281093693242614310092589859399058587648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-181126755972099491126044196008279859310001927701961025839925339006099387986897015831528784324512912134420110465058332518790979131326992248 : Int) * 1972530434219679168520703770278266547469047655648801238014215923619289037167168320789702113222421091695093714416061852171036860769655733777314813572454117539840 + (193692101312528708373404083965563108134210378909360448386200748680666462272801370173277139490399113088087639218462455358856889261526535016422998801891 : Int) * 558521202853986139837502249745498696352988386070877478953452335028511893175004134983274150349691657735753787264562518791312711150949802395) * (4339566955283294170745548294612186404431904842427362723631275031962435881767770305737344649089326401729206171715336074776281093693242614310092589859399058587648 : Int) = (-1407308586817736348495393335058147695276160601358215098654406507606658676985326428146520540471038454553074604991319504789628134501475316908706530836897144295795 : Int) * 558521202853986139837502249745498696352988386070877478953452335028511893175004134983274150349691657735753787264562518791312711150949802395 * 1972530434219679168520703770278266547469047655648801238014215923619289037167168320789702113222421091695093714416061852171036860769655733777314813572454117539840 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082E0LogY) * q11EdgeS000G039082E0LogP6) / ((1 : Rat) - (q11EdgeS000G039082E0LogY ^ 2))))) = N3.frac (-1407308586817736348495393335058147695276160601358215098654406507606658676985326428146520540471038454553074604991319504789628134501475316908706530836897144295795) (4339566955283294170745548294612186404431904842427362723631275031962435881767770305737344649089326401729206171715336074776281093693242614310092589859399058587648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4339566955283294170745548294612186404431904842427362723631275031962435881767770305737344649089326401729206171715336074776281093693242614310092589859399058587648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (794985897645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7232611592138823617909247157686977340719841404045604539385458386604059802946283842895574415148877336215343619525560124627135156155404357183487649765665097646080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1407308586817736348495393335058147695276160601358215098654406507606658676985326428146520540471038454553074604991319504789628134501475316908706530836897144295795 : Int) * 794985897645 + (1 : Int) * 4339566955283294170745548294612186404431904842427362723631275031962435881767770305737344649089326401729206171715336074776281093693242614310092589859399058587648) * (7232611592138823617909247157686977340719841404045604539385458386604059802946283842895574415148877336215343619525560124627135156155404357183487649765665097646080 : Int) = (-2345514311353796128130879324393759123849190108139899827904739533095649357081884384465892393802975341476086521886025448588497024859543975187319469562535359110421 : Int) * 4339566955283294170745548294612186404431904842427362723631275031962435881767770305737344649089326401729206171715336074776281093693242614310092589859399058587648 * 794985897645 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082E0LogY) * q11EdgeS000G039082E0LogP6) / ((1 : Rat) - (q11EdgeS000G039082E0LogY ^ 2))))) + ((q11EdgeS000G039082E0LogUp - q11EdgeS000G039082E0LogDown) / q11EdgeS000G039082E0LogDown)) = N3.frac (-2345514311353796128130879324393759123849190108139899827904739533095649357081884384465892393802975341476086521886025448588497024859543975187319469562535359110421) (7232611592138823617909247157686977340719841404045604539385458386604059802946283842895574415148877336215343619525560124627135156155404357183487649765665097646080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G039082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7232611592138823617909247157686977340719841404045604539385458386604059802946283842895574415148877336215343619525560124627135156155404357183487649765665097646080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (689755591596491205016064372795770391532882824329910711229844893131643276495579132356221620097053273793730127289348614180291667571583209722851529099051008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2345514311353796128130879324393759123849190108139899827904739533095649357081884384465892393802975341476086521886025448588497024859543975187319469562535359110421 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 7232611592138823617909247157686977340719841404045604539385458386604059802946283842895574415148877336215343619525560124627135156155404357183487649765665097646080) * (689755591596491205016064372795770391532882824329910711229844893131643276495579132356221620097053273793730127289348614180291667571583209722851529099051008000000000000000000000 : Int) = (1210620755021554179884324911770785397848682050930026390383392284423578235757746946804923817686944487254599848329225918452457458598776059276013667265434270840477451805609926907 : Int) * 7232611592138823617909247157686977340719841404045604539385458386604059802946283842895574415148877336215343619525560124627135156155404357183487649765665097646080 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082E0LogY) * q11EdgeS000G039082E0LogP6) / ((1 : Rat) - (q11EdgeS000G039082E0LogY ^ 2))))) + ((q11EdgeS000G039082E0LogUp - q11EdgeS000G039082E0LogDown) / q11EdgeS000G039082E0LogDown)) + ((q11EdgeS000G039082E0LogK : Rat) * L2.hi)) = N3.frac (1210620755021554179884324911770785397848682050930026390383392284423578235757746946804923817686944487254599848329225918452457458598776059276013667265434270840477451805609926907) (689755591596491205016064372795770391532882824329910711229844893131643276495579132356221620097053273793730127289348614180291667571583209722851529099051008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2069266774789473615048193118387311174598648472989732133689534679394929829486737397068664860291159821381190381868045842540875002714749629168554587297153024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1929801821167 : Int) * 2069266774789473615048193118387311174598648472989732133689534679394929829486737397068664860291159821381190381868045842540875002714749629168554587297153024000000000000000000000 ≤ (3631862264655677441097881562222985431232508146413508742146440130717560476172194251248512431017139931517832241046638752269874501689031590469871233246995537035061754826325040399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 702990080235940688502601771986608517868852587473905023856083494132357123726768587168592287061269476784734022867825322714082020699781777422642877346783825775669345173450522624 rfl
  have hInt115 : (3631862264655677441097881562222985431232508146413508742146440130717560476172194251248512431017139931517832241046638752269874501689031590469871233246995537035061754826325040399 : Int) * 1099511627776 < ((1929801821167 : Int)+1) * 2069266774789473615048193118387311174598648472989732133689534679394929829486737397068664860291159821381190381868045842540875002714749629168554587297153024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1366276694553532926545591346400702656729795885515827109833451185262572705759968809900072573229890344596456359000220519826792982014967851745911709950369198224330654826549477375 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082E0LogY) * q11EdgeS000G039082E0LogP6) / ((1 : Rat) - (q11EdgeS000G039082E0LogY ^ 2))))) + ((q11EdgeS000G039082E0LogK : Rat) * L2.lo))) = N3.frac (1929801821167) 1099511627776 := root129_rdn_cert (1929801821167 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (689755591596491205016064372795770391532882824329910711229844893131643276495579132356221620097053273793730127289348614180291667571583209722851529099051008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1929801821385 : Int)-1) * 689755591596491205016064372795770391532882824329910711229844893131643276495579132356221620097053273793730127289348614180291667571583209722851529099051008000000000000000000000 < (1210620755021554179884324911770785397848682050930026390383392284423578235757746946804923817686944487254599848329225918452457458598776059276013667265434270840477451805609926907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451990466452815527294553558960084234235651323635745938071649206360508038836979148991885746634329417650785123646984935332466692196712665882770007027859591810761062019950968831 rfl
  have hInt119 : (1210620755021554179884324911770785397848682050930026390383392284423578235757746946804923817686944487254599848329225918452457458598776059276013667265434270840477451805609926907 : Int) * 1099511627776 ≤ (1929801821385 : Int) * 689755591596491205016064372795770391532882824329910711229844893131643276495579132356221620097053273793730127289348614180291667571583209722851529099051008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 237765125143675677721510813835686157297231500694164773158195686771135237658599983364335873462723856142945003642363678847824975374870543840081522071191416189238937980049031168 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082E0LogY) * q11EdgeS000G039082E0LogP6) / ((1 : Rat) - (q11EdgeS000G039082E0LogY ^ 2))))) + ((q11EdgeS000G039082E0LogUp - q11EdgeS000G039082E0LogDown) / q11EdgeS000G039082E0LogDown)) + ((q11EdgeS000G039082E0LogK : Rat) * L2.hi))) = N3.frac (1929801821385) 1099511627776 := root129_rup_cert (1929801821385 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G039082E0LogPositive.lo = N3.frac (1929801821167) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G039082E0LogPositive.hi = N3.frac (1929801821385) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1929801821167 : Int) * 1099511627776 = (1929801821167 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082E0LogY) * q11EdgeS000G039082E0LogP6) / ((1 : Rat) - (q11EdgeS000G039082E0LogY ^ 2))))) + ((q11EdgeS000G039082E0LogK : Rat) * L2.lo))) = q11EdgeS000G039082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1929801821385 : Int) * 1099511627776 = (1929801821385 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G039082E0LogY * q11EdgeS000G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082E0LogY) * q11EdgeS000G039082E0LogP6) / ((1 : Rat) - (q11EdgeS000G039082E0LogY ^ 2))))) + ((q11EdgeS000G039082E0LogUp - q11EdgeS000G039082E0LogDown) / q11EdgeS000G039082E0LogDown)) + ((q11EdgeS000G039082E0LogK : Rat) * L2.hi))) = q11EdgeS000G039082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G039082E0LogValue : QI := ⟨((1929801821167 : Rat) / 1099511627776), ((1929801821385 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G039082E0LogValue_exact : logI q11EdgeS000G039082E0LogArgument = q11EdgeS000G039082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G039082E0LogArgument q11EdgeS000G039082E0LogK q11EdgeS000G039082E0LogPositive q11EdgeS000G039082E0LogValue q11EdgeS000G039082E0LogK_exact q11EdgeS000G039082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082E0LogArgument = N3.frac (144872833532135955675264146695346687112997601) (25045941929481746637651382504050840025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25045941929481746637651382504050840025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25045941929481746637651382504050840024999999 rfl
  have hInt7 : (0 : Int) * 25045941929481746637651382504050840025000000 < (144872833532135955675264146695346687112997601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144872833532135955675264146695346687112997600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G039082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082E0LogPositive.lo = N3.frac (1929801821167) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G039082E0LogPositive.hi = N3.frac (1929801821385) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G039082E0LogValue.lo = N3.frac (1929801821167) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G039082E0LogValue.hi = N3.frac (1929801821385) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1929801821167 : Int) * 1099511627776 = (1929801821167 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G039082E0LogPositive.lo = q11EdgeS000G039082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1929801821385 : Int) * 1099511627776 = (1929801821385 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G039082E0LogPositive.hi = q11EdgeS000G039082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G039082E0AtanMagnitude : Rat := ((12031310268949491778801 : Rat) / 346996749850000000000)
def q11EdgeS000G039082E0AtanReduced : Rat := ((346996749850000000000 : Rat) / 12031310268949491778801)
def q11EdgeS000G039082E0AtanRatio : Rat := ((346996749850000000000 : Rat) / 12031310268949491778801)
def q11EdgeS000G039082E0AtanDown : Rat := ((247743539 : Rat) / 8589934592)
def q11EdgeS000G039082E0AtanUp : Rat := ((31711172993 : Rat) / 1099511627776)
def q11EdgeS000G039082E0AtanIndex : Nat := 0
theorem q11EdgeS000G039082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G039082E0AtanArgument = q11EdgeS000G039082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G039082E0AtanArgument = N3.frac (12031310268949491778801) (346996749850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (0 : Int) * 346996749850000000000 ≤ (12031310268949491778801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031310268949491778801 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G039082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G039082E0AtanMagnitude = N3.frac (12031310268949491778801) (346996749850000000000) := rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031310268949491778801 : Int) * 346996749850000000000 = (12031310268949491778801 : Int) * 346996749850000000000 := rfl
  have hBridge11 : q11EdgeS000G039082E0AtanArgument = q11EdgeS000G039082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G039082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G039082E0AtanMagnitude = q11EdgeS000G039082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G039082E0AtanMagnitude = N3.frac (12031310268949491778801) (346996749850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (1 : Int) * 346996749850000000000 < (12031310268949491778801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11684313519099491778800 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G039082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12031310268949491778801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031310268949491778801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 346996749850000000000 * (12031310268949491778801 : Int) = (346996749850000000000 : Int) * 1 * (12031310268949491778801 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G039082E0AtanMagnitude) = N3.frac (346996749850000000000) (12031310268949491778801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G039082E0AtanReduced = N3.frac (346996749850000000000) (12031310268949491778801) := rfl
  have hInt14 : (12031310268949491778801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12031310268949491778801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (346996749850000000000 : Int) * 12031310268949491778801 = (346996749850000000000 : Int) * 12031310268949491778801 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G039082E0AtanMagnitude) = q11EdgeS000G039082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G039082E0AtanIndex_exact : atIdx q11EdgeS000G039082E0AtanReduced = q11EdgeS000G039082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G039082E0AtanReduced = N3.frac (346996749850000000000) (12031310268949491778801) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12031310268949491778801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12031310268949491778800 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (346996749850000000000 : Int) * 8 < (1 : Int) * 12031310268949491778801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9255336270149491778800 rfl
  have hBridge13 : q11EdgeS000G039082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G039082E0AtanIndex]
theorem q11EdgeS000G039082E0AtanRatio_exact : (q11EdgeS000G039082E0AtanReduced - (q11EdgeS000G039082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G039082E0AtanReduced * ((q11EdgeS000G039082E0AtanIndex : Rat) / 4)) = q11EdgeS000G039082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G039082E0AtanReduced = N3.frac (346996749850000000000) (12031310268949491778801) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G039082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G039082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G039082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G039082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12031310268949491778801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12031310268949491778801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((346996749850000000000 : Int) * 1 - (0 : Int) * 12031310268949491778801) * (12031310268949491778801 : Int) = (346996749850000000000 : Int) * 12031310268949491778801 * 1 := rfl
  have hBridge16 : (q11EdgeS000G039082E0AtanReduced - ((q11EdgeS000G039082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (346996749850000000000) (12031310268949491778801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12031310268949491778801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (346996749850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12031310268949491778801 * 1 := rfl
  have hBridge22 : (q11EdgeS000G039082E0AtanReduced * ((q11EdgeS000G039082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G039082E0AtanReduced * ((q11EdgeS000G039082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12031310268949491778801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12031310268949491778801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (346996749850000000000 : Int) * 1 * (12031310268949491778801 : Int) = (346996749850000000000 : Int) * 12031310268949491778801 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082E0AtanReduced - ((q11EdgeS000G039082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082E0AtanReduced * ((q11EdgeS000G039082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (346996749850000000000) (12031310268949491778801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G039082E0AtanRatio = N3.frac (346996749850000000000) (12031310268949491778801) := rfl
  have hInt35 : (12031310268949491778801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12031310268949491778801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (346996749850000000000 : Int) * 12031310268949491778801 = (346996749850000000000 : Int) * 12031310268949491778801 := rfl
  have hBridge38 : ((q11EdgeS000G039082E0AtanReduced - ((q11EdgeS000G039082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082E0AtanReduced * ((q11EdgeS000G039082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G039082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G039082E0AtanDown_exact : rdn q11EdgeS000G039082E0AtanRatio = q11EdgeS000G039082E0AtanDown := by
  have hBridge1 : q11EdgeS000G039082E0AtanRatio = N3.frac (346996749850000000000) (12031310268949491778801) := rfl
  have hInt2 : 0 < (12031310268949491778801 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (31711172992 : Int) * 12031310268949491778801 ≤ (346996749850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1471603925559690657408 rfl
  have hInt4 : (346996749850000000000 : Int) * 1099511627776 < ((31711172992 : Int)+1) * 12031310268949491778801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10559706343389801121392 rfl
  have hBridge5 : (rdn q11EdgeS000G039082E0AtanRatio) = N3.frac (31711172992) 1099511627776 := root129_rdn_cert (31711172992 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082E0AtanDown = N3.frac (247743539) (8589934592) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31711172992 : Int) * 8589934592 = (247743539 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G039082E0AtanRatio) = q11EdgeS000G039082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G039082E0AtanUp_exact : rup q11EdgeS000G039082E0AtanRatio = q11EdgeS000G039082E0AtanUp := by
  have hBridge1 : q11EdgeS000G039082E0AtanRatio = N3.frac (346996749850000000000) (12031310268949491778801) := rfl
  have hInt2 : 0 < (12031310268949491778801 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((31711172993 : Int)-1) * 12031310268949491778801 < (346996749850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1471603925559690657407 rfl
  have hInt4 : (346996749850000000000 : Int) * 1099511627776 ≤ (31711172993 : Int) * 12031310268949491778801 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10559706343389801121393 rfl
  have hBridge5 : (rup q11EdgeS000G039082E0AtanRatio) = N3.frac (31711172993) 1099511627776 := root129_rup_cert (31711172993 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082E0AtanUp = N3.frac (31711172993) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31711172993 : Int) * 1099511627776 = (31711172993 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G039082E0AtanRatio) = q11EdgeS000G039082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G039082E0AtanH0 : Rat := ((7576723425075624135923050233039250003917198309397273170578236435075010286868733622232174030310654547757 : Rat) / (3465 * 2 ^ 330))
def q11EdgeS000G039082E0AtanH1 : Rat := ((34220327649767824254806179019091588988547606411564948622084466367757656140859878043 : Rat) / (3465 * 2 ^ 264))
def q11EdgeS000G039082E0AtanH2 : Rat := ((278236710239790772761245557302136522349973910436293598025291997 : Rat) / (3465 * 2 ^ 198))
def q11EdgeS000G039082E0AtanH3 : Rat := ((538658787930558431367917187506620763322799 : Rat) / (693 * 2 ^ 132))
def q11EdgeS000G039082E0AtanH4 : Rat := ((811104347493174070415 : Rat) / (99 * 2 ^ 66))
def q11EdgeS000G039082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082E0AtanP1 : Rat := ((61376861116244521 : Rat) / (1 * 2 ^ 66))
def q11EdgeS000G039082E0AtanP2 : Rat := ((3767119080482768628369950662519441 : Rat) / (1 * 2 ^ 132))
def q11EdgeS000G039082E0AtanP3 : Rat := ((231213944611145656059303006349005565612906072232761 : Rat) / (1 * 2 ^ 198))
def q11EdgeS000G039082E0AtanP4 : Rat := ((14191186166537340222548806427409457655749826602492469327909702952481 : Rat) / (1 * 2 ^ 264))
def q11EdgeS000G039082E0AtanP5 : Rat := ((871010462418332820500046500595236274898276634217704032725671761795771293104439606601 : Rat) / (1 * 2 ^ 330))
def q11EdgeS000G039082E0AtanP6 : Rat := ((53459888182645931365376904898177120046008769775302355225872221859328203397836982009720444503761683121 : Rat) / (1 * 2 ^ 396))
theorem q11EdgeS000G039082E0AtanH6_exact : hsum (-q11EdgeS000G039082E0AtanDown ^ 2) 6 0 = q11EdgeS000G039082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G039082E0AtanDown = N3.frac (247743539) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (247743539 : Int) * (247743539 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (61376861116244521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E0AtanDown ^ 2) = (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) := pow_two q11EdgeS000G039082E0AtanDown
  have hBridge8 : (q11EdgeS000G039082E0AtanDown ^ 2) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082E0AtanDown ^ 2)) = N3.frac (-61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G039082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G039082E0AtanH5_exact : hsum (-q11EdgeS000G039082E0AtanDown ^ 2) 5 1 = q11EdgeS000G039082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G039082E0AtanDown = N3.frac (247743539) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (247743539 : Int) * (247743539 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (61376861116244521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E0AtanDown ^ 2) = (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) := pow_two q11EdgeS000G039082E0AtanDown
  have hBridge8 : (q11EdgeS000G039082E0AtanDown ^ 2) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082E0AtanDown ^ 2)) = N3.frac (-61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-61376861116244521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082E0AtanDown ^ 2)) * q11EdgeS000G039082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082E0AtanDown ^ 2)) * q11EdgeS000G039082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082E0AtanDown ^ 2)) * q11EdgeS000G039082E0AtanH6)) = q11EdgeS000G039082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082E0AtanDown ^ 2) 5 0 q11EdgeS000G039082E0AtanH6 q11EdgeS000G039082E0AtanH5 q11EdgeS000G039082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a89f1c03bede66db : q11EdgeS000G039082E0AtanH4 = N3.frac (811104347493174070415) (((99 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS000G039082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E0AtanH4_exact : hsum (-q11EdgeS000G039082E0AtanDown ^ 2) 4 2 = q11EdgeS000G039082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G039082E0AtanDown = N3.frac (247743539) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (247743539 : Int) * (247743539 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (61376861116244521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E0AtanDown ^ 2) = (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) := pow_two q11EdgeS000G039082E0AtanDown
  have hBridge8 : (q11EdgeS000G039082E0AtanDown ^ 2) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082E0AtanDown ^ 2)) = N3.frac (-61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082E0AtanH4 = N3.frac (811104347493174070415) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_a89f1c03bede66db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-61376861116244521 : Int) * (1 : Int) * (((11 * 2 ^ 66 : Nat) : Int) : Int) = (-61376861116244521 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082E0AtanDown ^ 2)) * q11EdgeS000G039082E0AtanH5) = N3.frac (-61376861116244521) (((11 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 66 : Nat) : Int) + (-61376861116244521 : Int) * 9) * (((99 * 2 ^ 66 : Nat) : Int) : Int) = (811104347493174070415 : Int) * 9 * ((11 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082E0AtanDown ^ 2)) * q11EdgeS000G039082E0AtanH5)) = N3.frac (811104347493174070415) (((99 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (811104347493174070415 : Int) * ((99 * 2 ^ 66 : Nat) : Int) = (811104347493174070415 : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082E0AtanDown ^ 2)) * q11EdgeS000G039082E0AtanH5)) = q11EdgeS000G039082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082E0AtanDown ^ 2) 4 1 q11EdgeS000G039082E0AtanH5 q11EdgeS000G039082E0AtanH4 q11EdgeS000G039082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_98f5c458bc892e59 : q11EdgeS000G039082E0AtanH3 = N3.frac (538658787930558431367917187506620763322799) (((693 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS000G039082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E0AtanH3_exact : hsum (-q11EdgeS000G039082E0AtanDown ^ 2) 3 3 = q11EdgeS000G039082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G039082E0AtanDown = N3.frac (247743539) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (247743539 : Int) * (247743539 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (61376861116244521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E0AtanDown ^ 2) = (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) := pow_two q11EdgeS000G039082E0AtanDown
  have hBridge8 : (q11EdgeS000G039082E0AtanDown ^ 2) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082E0AtanDown ^ 2)) = N3.frac (-61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082E0AtanH3 = N3.frac (538658787930558431367917187506620763322799) (((693 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_98f5c458bc892e59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082E0AtanH4 = N3.frac (811104347493174070415) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_a89f1c03bede66db
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-61376861116244521 : Int) * (811104347493174070415 : Int) * (((99 * 2 ^ 132 : Nat) : Int) : Int) = (-49783038886870679724027237900011946215 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082E0AtanDown ^ 2)) * q11EdgeS000G039082E0AtanH4) = N3.frac (-49783038886870679724027237900011946215) (((99 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 132 : Nat) : Int) + (-49783038886870679724027237900011946215 : Int) * 7) * (((693 * 2 ^ 132 : Nat) : Int) : Int) = (538658787930558431367917187506620763322799 : Int) * 7 * ((99 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082E0AtanDown ^ 2)) * q11EdgeS000G039082E0AtanH4)) = N3.frac (538658787930558431367917187506620763322799) (((693 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (538658787930558431367917187506620763322799 : Int) * ((693 * 2 ^ 132 : Nat) : Int) = (538658787930558431367917187506620763322799 : Int) * ((693 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082E0AtanDown ^ 2)) * q11EdgeS000G039082E0AtanH4)) = q11EdgeS000G039082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082E0AtanDown ^ 2) 3 2 q11EdgeS000G039082E0AtanH4 q11EdgeS000G039082E0AtanH3 q11EdgeS000G039082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cad4b021e29e3c9b : q11EdgeS000G039082E0AtanH2 = N3.frac (278236710239790772761245557302136522349973910436293598025291997) (((3465 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS000G039082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E0AtanH2_exact : hsum (-q11EdgeS000G039082E0AtanDown ^ 2) 2 4 = q11EdgeS000G039082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G039082E0AtanDown = N3.frac (247743539) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (247743539 : Int) * (247743539 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (61376861116244521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E0AtanDown ^ 2) = (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) := pow_two q11EdgeS000G039082E0AtanDown
  have hBridge8 : (q11EdgeS000G039082E0AtanDown ^ 2) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082E0AtanDown ^ 2)) = N3.frac (-61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082E0AtanH2 = N3.frac (278236710239790772761245557302136522349973910436293598025291997) (((3465 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_cad4b021e29e3c9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082E0AtanH3 = N3.frac (538658787930558431367917187506620763322799) (((693 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_98f5c458bc892e59
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-61376861116244521 : Int) * (538658787930558431367917187506620763322799 : Int) * (((693 * 2 ^ 198 : Nat) : Int) : Int) = (-33061185615858495279875039193979707399551647315052138134279 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((693 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082E0AtanDown ^ 2)) * q11EdgeS000G039082E0AtanH3) = N3.frac (-33061185615858495279875039193979707399551647315052138134279) (((693 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 198 : Nat) : Int) + (-33061185615858495279875039193979707399551647315052138134279 : Int) * 5) * (((3465 * 2 ^ 198 : Nat) : Int) : Int) = (278236710239790772761245557302136522349973910436293598025291997 : Int) * 5 * ((693 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082E0AtanDown ^ 2)) * q11EdgeS000G039082E0AtanH3)) = N3.frac (278236710239790772761245557302136522349973910436293598025291997) (((3465 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (278236710239790772761245557302136522349973910436293598025291997 : Int) * ((3465 * 2 ^ 198 : Nat) : Int) = (278236710239790772761245557302136522349973910436293598025291997 : Int) * ((3465 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082E0AtanDown ^ 2)) * q11EdgeS000G039082E0AtanH3)) = q11EdgeS000G039082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082E0AtanDown ^ 2) 2 3 q11EdgeS000G039082E0AtanH3 q11EdgeS000G039082E0AtanH2 q11EdgeS000G039082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2b622b7ad3edbc1d : q11EdgeS000G039082E0AtanH1 = N3.frac (34220327649767824254806179019091588988547606411564948622084466367757656140859878043) (((3465 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS000G039082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E0AtanH1_exact : hsum (-q11EdgeS000G039082E0AtanDown ^ 2) 1 5 = q11EdgeS000G039082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G039082E0AtanDown = N3.frac (247743539) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (247743539 : Int) * (247743539 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (61376861116244521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E0AtanDown ^ 2) = (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) := pow_two q11EdgeS000G039082E0AtanDown
  have hBridge8 : (q11EdgeS000G039082E0AtanDown ^ 2) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082E0AtanDown ^ 2)) = N3.frac (-61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082E0AtanH1 = N3.frac (34220327649767824254806179019091588988547606411564948622084466367757656140859878043) (((3465 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_2b622b7ad3edbc1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082E0AtanH2 = N3.frac (278236710239790772761245557302136522349973910436293598025291997) (((3465 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_cad4b021e29e3c9b
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-61376861116244521 : Int) * (278236710239790772761245557302136522349973910436293598025291997 : Int) * (((3465 * 2 ^ 264 : Nat) : Int) : Int) = (-17077295921828408035289828277251605507262654371653353102352071702098031076398437 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((3465 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082E0AtanDown ^ 2)) * q11EdgeS000G039082E0AtanH2) = N3.frac (-17077295921828408035289828277251605507262654371653353102352071702098031076398437) (((3465 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 264 : Nat) : Int) + (-17077295921828408035289828277251605507262654371653353102352071702098031076398437 : Int) * 3) * (((3465 * 2 ^ 264 : Nat) : Int) : Int) = (34220327649767824254806179019091588988547606411564948622084466367757656140859878043 : Int) * 3 * ((3465 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082E0AtanDown ^ 2)) * q11EdgeS000G039082E0AtanH2)) = N3.frac (34220327649767824254806179019091588988547606411564948622084466367757656140859878043) (((3465 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (34220327649767824254806179019091588988547606411564948622084466367757656140859878043 : Int) * ((3465 * 2 ^ 264 : Nat) : Int) = (34220327649767824254806179019091588988547606411564948622084466367757656140859878043 : Int) * ((3465 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082E0AtanDown ^ 2)) * q11EdgeS000G039082E0AtanH2)) = q11EdgeS000G039082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082E0AtanDown ^ 2) 1 4 q11EdgeS000G039082E0AtanH2 q11EdgeS000G039082E0AtanH1 q11EdgeS000G039082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e6f7053ddb11e680 : q11EdgeS000G039082E0AtanH0 = N3.frac (7576723425075624135923050233039250003917198309397273170578236435075010286868733622232174030310654547757) (((3465 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS000G039082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E0AtanH0_exact : hsum (-q11EdgeS000G039082E0AtanDown ^ 2) 0 6 = q11EdgeS000G039082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G039082E0AtanDown = N3.frac (247743539) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (247743539 : Int) * (247743539 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (61376861116244521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082E0AtanDown ^ 2) = (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) := pow_two q11EdgeS000G039082E0AtanDown
  have hBridge8 : (q11EdgeS000G039082E0AtanDown ^ 2) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082E0AtanDown ^ 2)) = N3.frac (-61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082E0AtanH0 = N3.frac (7576723425075624135923050233039250003917198309397273170578236435075010286868733622232174030310654547757) (((3465 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_e6f7053ddb11e680
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082E0AtanH1 = N3.frac (34220327649767824254806179019091588988547606411564948622084466367757656140859878043) (((3465 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_2b622b7ad3edbc1d
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-61376861116244521 : Int) * (34220327649767824254806179019091588988547606411564948622084466367757656140859878043 : Int) * (((3465 * 2 ^ 330 : Nat) : Int) : Int) = (-2100336297512182027669983923308027031533768647707921637058716135476855357103951737299128074226952403 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((3465 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082E0AtanDown ^ 2)) * q11EdgeS000G039082E0AtanH1) = N3.frac (-2100336297512182027669983923308027031533768647707921637058716135476855357103951737299128074226952403) (((3465 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 330 : Nat) : Int) + (-2100336297512182027669983923308027031533768647707921637058716135476855357103951737299128074226952403 : Int) * 1) * (((3465 * 2 ^ 330 : Nat) : Int) : Int) = (7576723425075624135923050233039250003917198309397273170578236435075010286868733622232174030310654547757 : Int) * 1 * ((3465 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082E0AtanDown ^ 2)) * q11EdgeS000G039082E0AtanH1)) = N3.frac (7576723425075624135923050233039250003917198309397273170578236435075010286868733622232174030310654547757) (((3465 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7576723425075624135923050233039250003917198309397273170578236435075010286868733622232174030310654547757 : Int) * ((3465 * 2 ^ 330 : Nat) : Int) = (7576723425075624135923050233039250003917198309397273170578236435075010286868733622232174030310654547757 : Int) * ((3465 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082E0AtanDown ^ 2)) * q11EdgeS000G039082E0AtanH1)) = q11EdgeS000G039082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082E0AtanDown ^ 2) 0 5 q11EdgeS000G039082E0AtanH1 q11EdgeS000G039082E0AtanH0 q11EdgeS000G039082E0AtanH1_exact hBridge33
theorem q11EdgeS000G039082E0AtanP0_exact : (q11EdgeS000G039082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G039082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G039082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_31a6b138f29ba57a : q11EdgeS000G039082E0AtanP1 = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS000G039082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E0AtanP1_exact : (q11EdgeS000G039082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G039082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G039082E0AtanP1 = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_31a6b138f29ba57a
  have hBridge2 : q11EdgeS000G039082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082E0AtanDown = N3.frac (247743539) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (247743539 : Int) * (247743539 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (61376861116244521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E0AtanDown ^ 2) = (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) := pow_two q11EdgeS000G039082E0AtanDown
  have hBridge10 : (q11EdgeS000G039082E0AtanDown ^ 2) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (61376861116244521 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (61376861116244521 : Int) * 1 * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082E0AtanP0 * (q11EdgeS000G039082E0AtanDown ^ 2)) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61376861116244521 : Int) * ((1 * 2 ^ 66 : Nat) : Int) = (61376861116244521 : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082E0AtanP0 * (q11EdgeS000G039082E0AtanDown ^ 2)) = q11EdgeS000G039082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E0AtanDown ^ 2) 0 q11EdgeS000G039082E0AtanP0 q11EdgeS000G039082E0AtanP1 q11EdgeS000G039082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3cf7bcff4b1fcf71 : q11EdgeS000G039082E0AtanP2 = N3.frac (3767119080482768628369950662519441) (((1 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS000G039082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E0AtanP2_exact : (q11EdgeS000G039082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G039082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G039082E0AtanP2 = N3.frac (3767119080482768628369950662519441) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_3cf7bcff4b1fcf71
  have hBridge2 : q11EdgeS000G039082E0AtanP1 = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_31a6b138f29ba57a
  have hBridge3 : q11EdgeS000G039082E0AtanDown = N3.frac (247743539) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (247743539 : Int) * (247743539 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (61376861116244521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E0AtanDown ^ 2) = (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) := pow_two q11EdgeS000G039082E0AtanDown
  have hBridge10 : (q11EdgeS000G039082E0AtanDown ^ 2) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61376861116244521 : Int) * (61376861116244521 : Int) * (((1 * 2 ^ 132 : Nat) : Int) : Int) = (3767119080482768628369950662519441 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082E0AtanP1 * (q11EdgeS000G039082E0AtanDown ^ 2)) = N3.frac (3767119080482768628369950662519441) (((1 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3767119080482768628369950662519441 : Int) * ((1 * 2 ^ 132 : Nat) : Int) = (3767119080482768628369950662519441 : Int) * ((1 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082E0AtanP1 * (q11EdgeS000G039082E0AtanDown ^ 2)) = q11EdgeS000G039082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E0AtanDown ^ 2) 1 q11EdgeS000G039082E0AtanP1 q11EdgeS000G039082E0AtanP2 q11EdgeS000G039082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3a3c96ebf476d95f : q11EdgeS000G039082E0AtanP3 = N3.frac (231213944611145656059303006349005565612906072232761) (((1 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS000G039082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E0AtanP3_exact : (q11EdgeS000G039082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G039082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G039082E0AtanP3 = N3.frac (231213944611145656059303006349005565612906072232761) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_3a3c96ebf476d95f
  have hBridge2 : q11EdgeS000G039082E0AtanP2 = N3.frac (3767119080482768628369950662519441) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_3cf7bcff4b1fcf71
  have hBridge3 : q11EdgeS000G039082E0AtanDown = N3.frac (247743539) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (247743539 : Int) * (247743539 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (61376861116244521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E0AtanDown ^ 2) = (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) := pow_two q11EdgeS000G039082E0AtanDown
  have hBridge10 : (q11EdgeS000G039082E0AtanDown ^ 2) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3767119080482768628369950662519441 : Int) * (61376861116244521 : Int) * (((1 * 2 ^ 198 : Nat) : Int) : Int) = (231213944611145656059303006349005565612906072232761 : Int) * ((1 * 2 ^ 132 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082E0AtanP2 * (q11EdgeS000G039082E0AtanDown ^ 2)) = N3.frac (231213944611145656059303006349005565612906072232761) (((1 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (231213944611145656059303006349005565612906072232761 : Int) * ((1 * 2 ^ 198 : Nat) : Int) = (231213944611145656059303006349005565612906072232761 : Int) * ((1 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082E0AtanP2 * (q11EdgeS000G039082E0AtanDown ^ 2)) = q11EdgeS000G039082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E0AtanDown ^ 2) 2 q11EdgeS000G039082E0AtanP2 q11EdgeS000G039082E0AtanP3 q11EdgeS000G039082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7bf86523ed10edca : q11EdgeS000G039082E0AtanP4 = N3.frac (14191186166537340222548806427409457655749826602492469327909702952481) (((1 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS000G039082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E0AtanP4_exact : (q11EdgeS000G039082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G039082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G039082E0AtanP4 = N3.frac (14191186166537340222548806427409457655749826602492469327909702952481) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_7bf86523ed10edca
  have hBridge2 : q11EdgeS000G039082E0AtanP3 = N3.frac (231213944611145656059303006349005565612906072232761) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_3a3c96ebf476d95f
  have hBridge3 : q11EdgeS000G039082E0AtanDown = N3.frac (247743539) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (247743539 : Int) * (247743539 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (61376861116244521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E0AtanDown ^ 2) = (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) := pow_two q11EdgeS000G039082E0AtanDown
  have hBridge10 : (q11EdgeS000G039082E0AtanDown ^ 2) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (231213944611145656059303006349005565612906072232761 : Int) * (61376861116244521 : Int) * (((1 * 2 ^ 264 : Nat) : Int) : Int) = (14191186166537340222548806427409457655749826602492469327909702952481 : Int) * ((1 * 2 ^ 198 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082E0AtanP3 * (q11EdgeS000G039082E0AtanDown ^ 2)) = N3.frac (14191186166537340222548806427409457655749826602492469327909702952481) (((1 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14191186166537340222548806427409457655749826602492469327909702952481 : Int) * ((1 * 2 ^ 264 : Nat) : Int) = (14191186166537340222548806427409457655749826602492469327909702952481 : Int) * ((1 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082E0AtanP3 * (q11EdgeS000G039082E0AtanDown ^ 2)) = q11EdgeS000G039082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E0AtanDown ^ 2) 3 q11EdgeS000G039082E0AtanP3 q11EdgeS000G039082E0AtanP4 q11EdgeS000G039082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dee909e21d714248 : q11EdgeS000G039082E0AtanP5 = N3.frac (871010462418332820500046500595236274898276634217704032725671761795771293104439606601) (((1 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS000G039082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E0AtanP5_exact : (q11EdgeS000G039082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G039082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G039082E0AtanP5 = N3.frac (871010462418332820500046500595236274898276634217704032725671761795771293104439606601) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_dee909e21d714248
  have hBridge2 : q11EdgeS000G039082E0AtanP4 = N3.frac (14191186166537340222548806427409457655749826602492469327909702952481) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_7bf86523ed10edca
  have hBridge3 : q11EdgeS000G039082E0AtanDown = N3.frac (247743539) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (247743539 : Int) * (247743539 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (61376861116244521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E0AtanDown ^ 2) = (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) := pow_two q11EdgeS000G039082E0AtanDown
  have hBridge10 : (q11EdgeS000G039082E0AtanDown ^ 2) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14191186166537340222548806427409457655749826602492469327909702952481 : Int) * (61376861116244521 : Int) * (((1 * 2 ^ 330 : Nat) : Int) : Int) = (871010462418332820500046500595236274898276634217704032725671761795771293104439606601 : Int) * ((1 * 2 ^ 264 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082E0AtanP4 * (q11EdgeS000G039082E0AtanDown ^ 2)) = N3.frac (871010462418332820500046500595236274898276634217704032725671761795771293104439606601) (((1 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (871010462418332820500046500595236274898276634217704032725671761795771293104439606601 : Int) * ((1 * 2 ^ 330 : Nat) : Int) = (871010462418332820500046500595236274898276634217704032725671761795771293104439606601 : Int) * ((1 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082E0AtanP4 * (q11EdgeS000G039082E0AtanDown ^ 2)) = q11EdgeS000G039082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E0AtanDown ^ 2) 4 q11EdgeS000G039082E0AtanP4 q11EdgeS000G039082E0AtanP5 q11EdgeS000G039082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6dd30b1da7fb55fe : q11EdgeS000G039082E0AtanP6 = N3.frac (53459888182645931365376904898177120046008769775302355225872221859328203397836982009720444503761683121) (((1 * 2 ^ 396 : Nat) : Int)) := by simp only [q11EdgeS000G039082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E0AtanP6_exact : (q11EdgeS000G039082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G039082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G039082E0AtanP6 = N3.frac (53459888182645931365376904898177120046008769775302355225872221859328203397836982009720444503761683121) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_6dd30b1da7fb55fe
  have hBridge2 : q11EdgeS000G039082E0AtanP5 = N3.frac (871010462418332820500046500595236274898276634217704032725671761795771293104439606601) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_dee909e21d714248
  have hBridge3 : q11EdgeS000G039082E0AtanDown = N3.frac (247743539) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (247743539 : Int) * (247743539 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (61376861116244521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082E0AtanDown ^ 2) = (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanDown) := pow_two q11EdgeS000G039082E0AtanDown
  have hBridge10 : (q11EdgeS000G039082E0AtanDown ^ 2) = N3.frac (61376861116244521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (871010462418332820500046500595236274898276634217704032725671761795771293104439606601 : Int) * (61376861116244521 : Int) * (((1 * 2 ^ 396 : Nat) : Int) : Int) = (53459888182645931365376904898177120046008769775302355225872221859328203397836982009720444503761683121 : Int) * ((1 * 2 ^ 330 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082E0AtanP5 * (q11EdgeS000G039082E0AtanDown ^ 2)) = N3.frac (53459888182645931365376904898177120046008769775302355225872221859328203397836982009720444503761683121) (((1 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53459888182645931365376904898177120046008769775302355225872221859328203397836982009720444503761683121 : Int) * ((1 * 2 ^ 396 : Nat) : Int) = (53459888182645931365376904898177120046008769775302355225872221859328203397836982009720444503761683121 : Int) * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082E0AtanP5 * (q11EdgeS000G039082E0AtanDown ^ 2)) = q11EdgeS000G039082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082E0AtanDown ^ 2) 5 q11EdgeS000G039082E0AtanP5 q11EdgeS000G039082E0AtanP6 q11EdgeS000G039082E0AtanP5_exact hBridge19
def q11EdgeS000G039082E0AtanSeries : QI := ⟨((1800556848074969168423186232188818751584774741136292635574608835289886236171823308518324587486211509090990383553943016715861280292901 : Rat) / (45045 * 2 ^ 429)), ((1800556848131764796326700379622453212390164116883688757125979112997679231347779870942827812606911763997832300336791398615931356315611 : Rat) / (45045 * 2 ^ 429))⟩
def q11EdgeS000G039082E0AtanShifted : QI := ⟨((1800556848074969168423186232188818751584774741136292635574608835289886236171823308518324587486211509090990383553943016715861280292901 : Rat) / (45045 * 2 ^ 429)), ((1800556848131764796326700379622453212390164116883688757125979112997679231347779870942827812606911763997832300336791398615931356315611 : Rat) / (45045 * 2 ^ 429))⟩
def q11EdgeS000G039082E0AtanPositive : QI := ⟨((1836617912938609531414461437200334319220518777067412449464993009918039426184778573024006717710426098140726360839016651931595185570177100008008121809 : Rat) / (859165191650390625 * 2 ^ 429)), ((1836617912939692822052731842270883611292427032512114772140785819363583709846570225592756474850508672420157342181146374529452900104309124004982882863 : Rat) / (859165191650390625 * 2 ^ 429))⟩
def q11EdgeS000G039082E0AtanValue : QI := ⟨((1695406441373 : Rat) / 1099511627776), ((1695406441375 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_55a49829c4cd2907 : q11EdgeS000G039082E0AtanSeries.lo = N3.frac (1800556848074969168423186232188818751584774741136292635574608835289886236171823308518324587486211509090990383553943016715861280292901) (((45045 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS000G039082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d871cd35e2a9535f : q11EdgeS000G039082E0AtanSeries.hi = N3.frac (1800556848131764796326700379622453212390164116883688757125979112997679231347779870942827812606911763997832300336791398615931356315611) (((45045 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS000G039082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E0AtanSeries_exact : atser q11EdgeS000G039082E0AtanRatio = q11EdgeS000G039082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G039082E0AtanRatio q11EdgeS000G039082E0AtanDown q11EdgeS000G039082E0AtanUp q11EdgeS000G039082E0AtanH0 q11EdgeS000G039082E0AtanP6 q11EdgeS000G039082E0AtanSeries
    q11EdgeS000G039082E0AtanDown_exact q11EdgeS000G039082E0AtanUp_exact q11EdgeS000G039082E0AtanH0_exact q11EdgeS000G039082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082E0AtanDown = N3.frac (247743539) (8589934592) := rfl
  have hBridge5 : q11EdgeS000G039082E0AtanUp = N3.frac (31711172993) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G039082E0AtanH0 = N3.frac (7576723425075624135923050233039250003917198309397273170578236435075010286868733622232174030310654547757) (((3465 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_e6f7053ddb11e680
  have hBridge7 : q11EdgeS000G039082E0AtanP6 = N3.frac (53459888182645931365376904898177120046008769775302355225872221859328203397836982009720444503761683121) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_6dd30b1da7fb55fe
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (8589934592 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589934591 rfl
  have hInt10 : (0 : Int) * 8589934592 ≤ (247743539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 247743539 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G039082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (247743539 : Int) * (7576723425075624135923050233039250003917198309397273170578236435075010286868733622232174030310654547757 : Int) * (((3465 * 2 ^ 363 : Nat) : Int) : Int) = (1877084275352436466067393496407918521876210572134897412228802970804226778930265296020087873933054827067763692023 : Int) * 8589934592 * ((3465 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanH0) = N3.frac (1877084275352436466067393496407918521876210572134897412228802970804226778930265296020087873933054827067763692023) (((3465 * 2 ^ 363 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (247743539 : Int) * (53459888182645931365376904898177120046008769775302355225872221859328203397836982009720444503761683121 : Int) * (((1 * 2 ^ 429 : Nat) : Int) : Int) = (13244341892912981420409576488340834369026055449169640278692728605223129272291958868167475322015018188993105219 : Int) * 8589934592 * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanP6) = N3.frac (13244341892912981420409576488340834369026055449169640278692728605223129272291958868167475322015018188993105219) (((1 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13244341892912981420409576488340834369026055449169640278692728605223129272291958868167475322015018188993105219 : Int) * 1 * (((13 * 2 ^ 429 : Nat) : Int) : Int) = (13244341892912981420409576488340834369026055449169640278692728605223129272291958868167475322015018188993105219 : Int) * ((1 * 2 ^ 429 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanP6) / (13 : Rat)) = N3.frac (13244341892912981420409576488340834369026055449169640278692728605223129272291958868167475322015018188993105219) (((13 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1877084275352436466067393496407918521876210572134897412228802970804226778930265296020087873933054827067763692023 : Int) * ((13 * 2 ^ 429 : Nat) : Int) - (13244341892912981420409576488340834369026055449169640278692728605223129272291958868167475322015018188993105219 : Int) * ((3465 * 2 ^ 363 : Nat) : Int)) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (1800556848074969168423186232188818751584774741136292635574608835289886236171823308518324587486211509090990383553943016715861280292901 : Int) * ((3465 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanH0) - ((q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanP6) / (13 : Rat))) = N3.frac (1800556848074969168423186232188818751584774741136292635574608835289886236171823308518324587486211509090990383553943016715861280292901) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1877084275352436466067393496407918521876210572134897412228802970804226778930265296020087873933054827067763692023 : Int) * ((13 * 2 ^ 429 : Nat) : Int) + (13244341892912981420409576488340834369026055449169640278692728605223129272291958868167475322015018188993105219 : Int) * ((3465 * 2 ^ 363 : Nat) : Int)) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (1800556848074969168514969521506705712828213106200494617751959399552631843303163917752520873343194784047390987535507092765583499460571 : Int) * ((3465 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanH0) + ((q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanP6) / (13 : Rat))) = N3.frac (1800556848074969168514969521506705712828213106200494617751959399552631843303163917752520873343194784047390987535507092765583499460571) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31711172993 : Int) * 8589934592 - (247743539 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge43 : (q11EdgeS000G039082E0AtanUp - q11EdgeS000G039082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1800556848074969168514969521506705712828213106200494617751959399552631843303163917752520873343194784047390987535507092765583499460571 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (1800556848131764796326700379622453212390164116883688757125979112997679231347779870942827812606911763997832300336791398615931356315611 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanH0) + ((q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G039082E0AtanUp - q11EdgeS000G039082E0AtanDown)) = N3.frac (1800556848131764796326700379622453212390164116883688757125979112997679231347779870942827812606911763997832300336791398615931356315611) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G039082E0AtanSeries.lo = N3.frac (1800556848074969168423186232188818751584774741136292635574608835289886236171823308518324587486211509090990383553943016715861280292901) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_55a49829c4cd2907
  have hBridge52 : q11EdgeS000G039082E0AtanSeries.hi = N3.frac (1800556848131764796326700379622453212390164116883688757125979112997679231347779870942827812606911763997832300336791398615931356315611) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_d871cd35e2a9535f
  have hInt53 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1800556848074969168423186232188818751584774741136292635574608835289886236171823308518324587486211509090990383553943016715861280292901 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) = (1800556848074969168423186232188818751584774741136292635574608835289886236171823308518324587486211509090990383553943016715861280292901 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanH0) - ((q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanP6) / (13 : Rat))) = q11EdgeS000G039082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1800556848131764796326700379622453212390164116883688757125979112997679231347779870942827812606911763997832300336791398615931356315611 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) = (1800556848131764796326700379622453212390164116883688757125979112997679231347779870942827812606911763997832300336791398615931356315611 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanH0) + ((q11EdgeS000G039082E0AtanDown * q11EdgeS000G039082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G039082E0AtanUp - q11EdgeS000G039082E0AtanDown)) = q11EdgeS000G039082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_aea859afaead095b : q11EdgeS000G039082E0AtanShifted.lo = N3.frac (1800556848074969168423186232188818751584774741136292635574608835289886236171823308518324587486211509090990383553943016715861280292901) (((45045 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS000G039082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac22a3bd911dda01 : q11EdgeS000G039082E0AtanShifted.hi = N3.frac (1800556848131764796326700379622453212390164116883688757125979112997679231347779870942827812606911763997832300336791398615931356315611) (((45045 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS000G039082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E0AtanShifted_exact : atanS q11EdgeS000G039082E0AtanReduced = q11EdgeS000G039082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G039082E0AtanReduced q11EdgeS000G039082E0AtanRatio q11EdgeS000G039082E0AtanIndex q11EdgeS000G039082E0AtanSeries q11EdgeS000G039082E0AtanShifted
    q11EdgeS000G039082E0AtanIndex_exact q11EdgeS000G039082E0AtanRatio_exact q11EdgeS000G039082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082E0AtanSeries.lo = N3.frac (1800556848074969168423186232188818751584774741136292635574608835289886236171823308518324587486211509090990383553943016715861280292901) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_55a49829c4cd2907
  have hBridge5 : q11EdgeS000G039082E0AtanSeries.hi = N3.frac (1800556848131764796326700379622453212390164116883688757125979112997679231347779870942827812606911763997832300336791398615931356315611) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_d871cd35e2a9535f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) + (1800556848074969168423186232188818751584774741136292635574608835289886236171823308518324587486211509090990383553943016715861280292901 : Int) * 1) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (1800556848074969168423186232188818751584774741136292635574608835289886236171823308518324587486211509090990383553943016715861280292901 : Int) * 1 * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G039082E0AtanSeries.lo) = N3.frac (1800556848074969168423186232188818751584774741136292635574608835289886236171823308518324587486211509090990383553943016715861280292901) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) + (1800556848131764796326700379622453212390164116883688757125979112997679231347779870942827812606911763997832300336791398615931356315611 : Int) * 1) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (1800556848131764796326700379622453212390164116883688757125979112997679231347779870942827812606911763997832300336791398615931356315611 : Int) * 1 * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G039082E0AtanSeries.hi) = N3.frac (1800556848131764796326700379622453212390164116883688757125979112997679231347779870942827812606911763997832300336791398615931356315611) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G039082E0AtanShifted.lo = N3.frac (1800556848074969168423186232188818751584774741136292635574608835289886236171823308518324587486211509090990383553943016715861280292901) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_aea859afaead095b
  have hBridge17 : q11EdgeS000G039082E0AtanShifted.hi = N3.frac (1800556848131764796326700379622453212390164116883688757125979112997679231347779870942827812606911763997832300336791398615931356315611) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_ac22a3bd911dda01
  have hInt18 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1800556848074969168423186232188818751584774741136292635574608835289886236171823308518324587486211509090990383553943016715861280292901 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) = (1800556848074969168423186232188818751584774741136292635574608835289886236171823308518324587486211509090990383553943016715861280292901 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G039082E0AtanSeries.lo) = q11EdgeS000G039082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1800556848131764796326700379622453212390164116883688757125979112997679231347779870942827812606911763997832300336791398615931356315611 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) = (1800556848131764796326700379622453212390164116883688757125979112997679231347779870942827812606911763997832300336791398615931356315611 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G039082E0AtanSeries.hi) = q11EdgeS000G039082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G039082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2e1b564e8cf31185 : q11EdgeS000G039082E0AtanPositive.lo = N3.frac (1836617912938609531414461437200334319220518777067412449464993009918039426184778573024006717710426098140726360839016651931595185570177100008008121809) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS000G039082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6a4875ec9c57fc70 : q11EdgeS000G039082E0AtanPositive.hi = N3.frac (1836617912939692822052731842270883611292427032512114772140785819363583709846570225592756474850508672420157342181146374529452900104309124004982882863) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS000G039082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082E0AtanPositive_exact : atanP q11EdgeS000G039082E0AtanMagnitude = q11EdgeS000G039082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G039082E0AtanMagnitude q11EdgeS000G039082E0AtanReduced q11EdgeS000G039082E0AtanShifted q11EdgeS000G039082E0AtanPositive
    q11EdgeS000G039082E0AtanReduced_exact q11EdgeS000G039082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082E0AtanMagnitude = N3.frac (12031310268949491778801) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (1 : Int) * 346996749850000000000 < (12031310268949491778801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11684313519099491778800 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G039082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G039082E0AtanShifted.lo = N3.frac (1800556848074969168423186232188818751584774741136292635574608835289886236171823308518324587486211509090990383553943016715861280292901) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_aea859afaead095b
  have hBridge24 : q11EdgeS000G039082E0AtanShifted.hi = N3.frac (1800556848131764796326700379622453212390164116883688757125979112997679231347779870942827812606911763997832300336791398615931356315611) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_ac22a3bd911dda01
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) - (1800556848131764796326700379622453212390164116883688757125979112997679231347779870942827812606911763997832300336791398615931356315611 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) = (1836617912938609531414461437200334319220518777067412449464993009918039426184778573024006717710426098140726360839016651931595185570177100008008121809 : Int) * 100000000000000000000 * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082E0AtanShifted.hi) = N3.frac (1836617912938609531414461437200334319220518777067412449464993009918039426184778573024006717710426098140726360839016651931595185570177100008008121809) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) - (1800556848074969168423186232188818751584774741136292635574608835289886236171823308518324587486211509090990383553943016715861280292901 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) = (1836617912939692822052731842270883611292427032512114772140785819363583709846570225592756474850508672420157342181146374529452900104309124004982882863 : Int) * 200000000000000000000 * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082E0AtanShifted.lo) = N3.frac (1836617912939692822052731842270883611292427032512114772140785819363583709846570225592756474850508672420157342181146374529452900104309124004982882863) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G039082E0AtanPositive.lo = N3.frac (1836617912938609531414461437200334319220518777067412449464993009918039426184778573024006717710426098140726360839016651931595185570177100008008121809) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_2e1b564e8cf31185
  have hBridge46 : q11EdgeS000G039082E0AtanPositive.hi = N3.frac (1836617912939692822052731842270883611292427032512114772140785819363583709846570225592756474850508672420157342181146374529452900104309124004982882863) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_6a4875ec9c57fc70
  have hInt47 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (1836617912938609531414461437200334319220518777067412449464993009918039426184778573024006717710426098140726360839016651931595185570177100008008121809 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) = (1836617912938609531414461437200334319220518777067412449464993009918039426184778573024006717710426098140726360839016651931595185570177100008008121809 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082E0AtanShifted.hi) = q11EdgeS000G039082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (1836617912939692822052731842270883611292427032512114772140785819363583709846570225592756474850508672420157342181146374529452900104309124004982882863 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) = (1836617912939692822052731842270883611292427032512114772140785819363583709846570225592756474850508672420157342181146374529452900104309124004982882863 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082E0AtanShifted.lo) = q11EdgeS000G039082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G039082E0AtanValue_exact : atanI q11EdgeS000G039082E0AtanArgument = q11EdgeS000G039082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G039082E0AtanArgument q11EdgeS000G039082E0AtanMagnitude q11EdgeS000G039082E0AtanPositive q11EdgeS000G039082E0AtanValue
    q11EdgeS000G039082E0AtanMagnitude_exact q11EdgeS000G039082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082E0AtanArgument = N3.frac (12031310268949491778801) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (0 : Int) * 346996749850000000000 ≤ (12031310268949491778801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031310268949491778801 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G039082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082E0AtanPositive.lo = N3.frac (1836617912938609531414461437200334319220518777067412449464993009918039426184778573024006717710426098140726360839016651931595185570177100008008121809) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_2e1b564e8cf31185
  have hBridge10 : q11EdgeS000G039082E0AtanPositive.hi = N3.frac (1836617912939692822052731842270883611292427032512114772140785819363583709846570225592756474850508672420157342181146374529452900104309124004982882863) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_6a4875ec9c57fc70
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1695406441373 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) ≤ (1836617912938609531414461437200334319220518777067412449464993009918039426184778573024006717710426098140726360839016651931595185570177100008008121809 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 917923827841162218855959472507003100008223516513663185216021551411567571500838883612778076941620952618270584327849810891241232004152645642075766784 rfl
  have hInt13 : (1836617912938609531414461437200334319220518777067412449464993009918039426184778573024006717710426098140726360839016651931595185570177100008008121809 : Int) * 1099511627776 < ((1695406441373 : Int)+1) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 273166816725107706735601529506443759554596041251378715691058647913856783148746899295047842428658047620119261498837276101367228795847354357924233215 rfl
  have hBridge14 : (rdn q11EdgeS000G039082E0AtanPositive.lo) = N3.frac (1695406441373) 1099511627776 := root129_rdn_cert (1695406441373 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1695406441375 : Int)-1) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) < (1836617912939692822052731842270883611292427032512114772140785819363583709846570225592756474850508672420157342181146374529452900104309124004982882863 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 917923836314087373630934714921853826982469519777569109095524711354564989286350323001821858600930522910017198623029881761267987407365871714265202687 rfl
  have hInt17 : (1836617912939692822052731842270883611292427032512114772140785819363583709846570225592756474850508672420157342181146374529452900104309124004982882863 : Int) * 1099511627776 ≤ (1695406441375 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 273166808252182551960626287091593032580350037987472791811555487970859365363235459906004060769348477328372647203657205231340473392634128285734797312 rfl
  have hBridge18 : (rup q11EdgeS000G039082E0AtanPositive.hi) = N3.frac (1695406441375) 1099511627776 := root129_rup_cert (1695406441375 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G039082E0AtanValue.lo = N3.frac (1695406441373) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G039082E0AtanValue.hi = N3.frac (1695406441375) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1695406441373 : Int) * 1099511627776 = (1695406441373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G039082E0AtanPositive.lo) = q11EdgeS000G039082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1695406441375 : Int) * 1099511627776 = (1695406441375 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G039082E0AtanPositive.hi) = q11EdgeS000G039082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G039082E0 : EV := ⟨⟨((-206059307509 : Rat) / 1099511627776), ((-103029653623 : Rat) / 549755813888)⟩, ⟨((1929801821167 : Rat) / 2199023255552), ((1929801821385 : Rat) / 2199023255552)⟩, ⟨((1695406441373 : Rat) / 1099511627776), ((1695406441375 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G039082E0AtU_exact : edge q11EdgeS000G039082E0U q11EdgeS000G039082Y = q11EdgeS000G039082E0 := by
  refine q11Edge082_exact q11EdgeS000G039082E0U q11EdgeS000G039082Y q11EdgeS000G039082E0LogArgument q11EdgeS000G039082E0AtanArgument q11EdgeS000G039082E0LogValue q11EdgeS000G039082E0AtanValue q11EdgeS000G039082E0
    q11EdgeS000G039082E0LogArgument_exact q11EdgeS000G039082E0AtanArgument_exact q11EdgeS000G039082E0LogValue_exact q11EdgeS000G039082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082E0U = N3.frac (12031310268949491778801) (5004592084224422245000) := rfl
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
  have hInt18 : (0 : Int) * 5004592084224422245000 ≤ (12031310268949491778801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031310268949491778801 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G039082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000918416844884449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000918416844884448 rfl
  have hInt22 : (0 : Int) * 1000918416844884449 ≤ (69399349970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69399349970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G039082E0LogValue.lo = N3.frac (1929801821167) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G039082E0LogValue.hi = N3.frac (1929801821385) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1929801821167 : Int) * (2199023255552 : Int) = (1929801821167 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E0LogValue.lo) = N3.frac (1929801821167) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1929801821385 : Int) * (2199023255552 : Int) = (1929801821385 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E0LogValue.hi) = N3.frac (1929801821385) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G039082E0AtanValue.lo = N3.frac (1695406441373) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G039082E0AtanValue.hi = N3.frac (1695406441375) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1929801821167 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-269221434385 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E0LogValue.lo) - (1 : Rat)) = N3.frac (-269221434385) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2201042875552191597237237710848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12031310268949491778801 : Int) * (-269221434385 : Int) * (2201042875552191597237237710848000 : Int) = (-647817321627512460761114071094477 : Int) * 5004592084224422245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E0LogValue.lo) - (1 : Rat))) = N3.frac (-647817321627512460761114071094477) (2201042875552191597237237710848000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (69399349970000000 : Int) * (1695406441373 : Int) * (8597823732625748426707959808 : Int) = (919219570048727455537578125 : Int) * 1000918416844884449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G039082Y * q11EdgeS000G039082E0AtanValue.lo) = N3.frac (919219570048727455537578125) (8597823732625748426707959808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2201042875552191597237237710848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2201042875552191597237237710848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-647817321627512460761114071094477 : Int) * 8597823732625748426707959808 + (919219570048727455537578125 : Int) * 2201042875552191597237237710848000) * (2201042875552191597237237710848000 : Int) = (-412497111695038232143494071094477 : Int) * 2201042875552191597237237710848000 * 8597823732625748426707959808 := rfl
  have hBridge57 : ((q11EdgeS000G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082E0AtanValue.lo)) = N3.frac (-412497111695038232143494071094477) (2201042875552191597237237710848000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1929801821385 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-269221434167 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E0LogValue.hi) - (1 : Rat)) = N3.frac (-269221434167) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11005214377760957986186188554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12031310268949491778801 : Int) * (-269221434167 : Int) * (11005214377760957986186188554240000 : Int) = (-3239086605514736665174581147693767 : Int) * 5004592084224422245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E0LogValue.hi) - (1 : Rat))) = N3.frac (-3239086605514736665174581147693767) (11005214377760957986186188554240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (69399349970000000 : Int) * (1695406441375 : Int) * (8597823732625748426707959808 : Int) = (919219570049811820380859375 : Int) * 1000918416844884449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G039082Y * q11EdgeS000G039082E0AtanValue.hi) = N3.frac (919219570049811820380859375) (8597823732625748426707959808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11005214377760957986186188554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11005214377760957986186188554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3239086605514736665174581147693767 : Int) * 8597823732625748426707959808 + (919219570049811820380859375 : Int) * 11005214377760957986186188554240000) * (11005214377760957986186188554240000 : Int) = (-2062485555850977535087081147693767 : Int) * 11005214377760957986186188554240000 * 8597823732625748426707959808 := rfl
  have hBridge77 : ((q11EdgeS000G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082E0AtanValue.hi)) = N3.frac (-2062485555850977535087081147693767) (11005214377760957986186188554240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2201042875552191597237237710848000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-206059307509 : Int) * 2201042875552191597237237710848000 ≤ (-412497111695038232143494071094477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1192693387347308568065781004238848 rfl
  have hInt80 : (-412497111695038232143494071094477 : Int) * 1099511627776 < ((-206059307509 : Int)+1) * 2201042875552191597237237710848000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008349488204883029171456706609151 rfl
  have hBridge81 : (rdn ((q11EdgeS000G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082E0AtanValue.lo))) = N3.frac (-206059307509) 1099511627776 := root129_rdn_cert (-206059307509 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11005214377760957986186188554240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-206059307246 : Int)-1) * 11005214377760957986186188554240000 < (-2062485555850977535087081147693767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7950695112193462436638862038007807 rfl
  have hInt84 : (-2062485555850977535087081147693767 : Int) * 1099511627776 ≤ (-206059307246 : Int) * 11005214377760957986186188554240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3054519265567495549547326516232192 rfl
  have hBridge85 : (rup ((q11EdgeS000G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082E0AtanValue.hi))) = N3.frac (-206059307246) 1099511627776 := root129_rup_cert (-206059307246 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G039082E0.g.lo = N3.frac (-206059307509) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-206059307509 : Int) * 1099511627776 = (-206059307509 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082E0AtanValue.lo))) = q11EdgeS000G039082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G039082E0.g.hi = N3.frac (-103029653623) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-206059307246 : Int) * 549755813888 = (-103029653623 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082E0AtanValue.hi))) = q11EdgeS000G039082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G039082E0.l.lo = N3.frac (1929801821167) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1929801821167 : Int) * 2199023255552 = (1929801821167 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E0LogValue.lo) = q11EdgeS000G039082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G039082E0.l.hi = N3.frac (1929801821385) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1929801821385 : Int) * 2199023255552 = (1929801821385 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082E0LogValue.hi) = q11EdgeS000G039082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G039082E0.a.lo = N3.frac (1695406441373) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1695406441373 : Int) * 1099511627776 = (1695406441373 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G039082E0AtanValue.lo = q11EdgeS000G039082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G039082E0.a.hi = N3.frac (1695406441375) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1695406441375 : Int) * 1099511627776 = (1695406441375 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G039082E0AtanValue.hi = q11EdgeS000G039082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G039082E0_exact : edge (q11EdgeS000G039082X) q11EdgeS000G039082Y = q11EdgeS000G039082E0 := by
  rw [q11EdgeS000G039082E0U_exact]
  exact q11EdgeS000G039082E0AtU_exact

end Li2Lean.P0.Q11Data
end
