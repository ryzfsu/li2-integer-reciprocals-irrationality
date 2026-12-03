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
def q11EdgeS000G039082P06U : Rat := ((7026718184725069533801 : Rat) / 5004592084224422245000)
def q11EdgeS000G039082P06LogArgument : Rat := ((49495175191952439887196004503614399481507601 : Rat) / 25045941929481746637651382504050840025000000)
def q11EdgeS000G039082P06AtanArgument : Rat := ((7026718184725069533801 : Rat) / 346996749850000000000)
theorem q11EdgeS000G039082P06U_exact : q11EdgeS000G039082X - pinnedEdge 6 = q11EdgeS000G039082P06U := by
  have hBridge1 : q11EdgeS000G039082X = N3.frac (12031310268949491778801) (5004592084224422245000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031310268949491778801 : Int) * 32 - (32 : Int) * 5004592084224422245000) * (5004592084224422245000 : Int) = (7026718184725069533801 : Int) * 5004592084224422245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G039082X - pinnedEdge 6) = N3.frac (7026718184725069533801) (5004592084224422245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G039082P06U = N3.frac (7026718184725069533801) (5004592084224422245000) := rfl
  have hInt9 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7026718184725069533801 : Int) * 5004592084224422245000 = (7026718184725069533801 : Int) * 5004592084224422245000 := rfl
  have hBridge12 : (q11EdgeS000G039082X - pinnedEdge 6) = q11EdgeS000G039082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G039082P06LogArgument_exact : q11EdgeS000G039082P06U ^ 2 + q11EdgeS000G039082Y ^ 2 = q11EdgeS000G039082P06LogArgument := by
  have hBridge1 : q11EdgeS000G039082P06U = N3.frac (7026718184725069533801) (5004592084224422245000) := rfl
  have hInt2 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7026718184725069533801 : Int) * (7026718184725069533801 : Int) * (25045941929481746637651382504050840025000000 : Int) = (49374768447545976412173504503614399481507601 : Int) * 5004592084224422245000 * 5004592084224422245000 := rfl
  have hBridge6 : (q11EdgeS000G039082P06U * q11EdgeS000G039082P06U) = N3.frac (49374768447545976412173504503614399481507601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P06U ^ 2) = (q11EdgeS000G039082P06U * q11EdgeS000G039082P06U) := pow_two q11EdgeS000G039082P06U
  have hBridge8 : (q11EdgeS000G039082P06U ^ 2) = N3.frac (49374768447545976412173504503614399481507601) (25045941929481746637651382504050840025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((49374768447545976412173504503614399481507601 : Int) * 1001837677179269865506055300162033601 + (4816269776258539000900000000000000 : Int) * 25045941929481746637651382504050840025000000) * (25045941929481746637651382504050840025000000 : Int) = (49495175191952439887196004503614399481507601 : Int) * 25045941929481746637651382504050840025000000 * 1001837677179269865506055300162033601 := rfl
  have hBridge21 : ((q11EdgeS000G039082P06U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = N3.frac (49495175191952439887196004503614399481507601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G039082P06LogArgument = N3.frac (49495175191952439887196004503614399481507601) (25045941929481746637651382504050840025000000) := rfl
  have hInt23 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49495175191952439887196004503614399481507601 : Int) * 25045941929481746637651382504050840025000000 = (49495175191952439887196004503614399481507601 : Int) * 25045941929481746637651382504050840025000000 := rfl
  have hBridge26 : ((q11EdgeS000G039082P06U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = q11EdgeS000G039082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G039082P06AtanArgument_exact : q11EdgeS000G039082P06U / q11EdgeS000G039082Y = q11EdgeS000G039082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G039082P06U = N3.frac (7026718184725069533801) (5004592084224422245000) := rfl
  have hBridge2 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69399349970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7026718184725069533801 : Int) * 1000918416844884449 * (346996749850000000000 : Int) = (7026718184725069533801 : Int) * 5004592084224422245000 * (69399349970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G039082P06U / q11EdgeS000G039082Y) = N3.frac (7026718184725069533801) (346996749850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G039082P06AtanArgument = N3.frac (7026718184725069533801) (346996749850000000000) := rfl
  have hInt10 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7026718184725069533801 : Int) * 346996749850000000000 = (7026718184725069533801 : Int) * 346996749850000000000 := rfl
  have hBridge13 : (q11EdgeS000G039082P06U / q11EdgeS000G039082Y) = q11EdgeS000G039082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G039082P06LogK : Int := 1
def q11EdgeS000G039082P06LogDown : Rat := ((33950435461 : Rat) / 34359738368)
def q11EdgeS000G039082P06LogUp : Rat := ((1086413934753 : Rat) / 1099511627776)
def q11EdgeS000G039082P06LogY : Rat := ((-409302907 : Rat) / 68310173829)
theorem q11EdgeS000G039082P06LogK_exact : logRed q11EdgeS000G039082P06LogArgument = q11EdgeS000G039082P06LogK := by
  have hBridge1 : q11EdgeS000G039082P06LogArgument = N3.frac (49495175191952439887196004503614399481507601) (25045941929481746637651382504050840025000000) := rfl
  have hInt2 : (25045941929481746637651382504050840025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-208121974173176382701827643730088374747599 : Int) * 49495175191952439887196004503614399481507601 + (411285532881913705478136340882646422260255 : Int) * 25045941929481746637651382504050840025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G039082P06LogArgument.num = (49495175191952439887196004503614399481507601 : Int) ∧ q11EdgeS000G039082P06LogArgument.den = (25045941929481746637651382504050840025000000 : Nat) := N3.canonical hInt2 (-208121974173176382701827643730088374747599) (411285532881913705478136340882646422260255) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49495175191952439887196004503614399481507601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49495175191952439887196004503614399481507601 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49495175191952439887196004503614399481507601 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (49495175191952439887196004503614399481507601 : Int) * 1 * (50091883858963493275302765008101680050000000 : Int) = (49495175191952439887196004503614399481507601 : Int) * 25045941929481746637651382504050840025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G039082P06LogArgument / pow2z (1 : Int)) = N3.frac (49495175191952439887196004503614399481507601) (50091883858963493275302765008101680050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50091883858963493275302765008101680050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50091883858963493275302765008101680049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49495175191952439887196004503614399481507601 : Int) * 3 ≤ (4 : Int) * 50091883858963493275302765008101680050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51882009859996653439623046521563521755477197 rfl
  have hBridge42 : (q11EdgeS000G039082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50091883858963493275302765008101680050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50091883858963493275302765008101680049999999 rfl
  have hInt45 : (2 : Int) * 50091883858963493275302765008101680050000000 ≤ (49495175191952439887196004503614399481507601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48301757857930333110982483494639838344522803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G039082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G039082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G039082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49495175191952439887196004503614399481507601 : Int) - (Nat.log2 25045941929481746637651382504050840025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G039082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G039082P06LogDown_exact : rdn (q11EdgeS000G039082P06LogArgument / pow2z q11EdgeS000G039082P06LogK) = q11EdgeS000G039082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G039082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G039082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P06LogArgument = N3.frac (49495175191952439887196004503614399481507601) (25045941929481746637651382504050840025000000) := rfl
  have hInt10 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50091883858963493275302765008101680050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49495175191952439887196004503614399481507601 : Int) * 1 * (50091883858963493275302765008101680050000000 : Int) = (49495175191952439887196004503614399481507601 : Int) * 25045941929481746637651382504050840025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P06LogArgument / pow2z q11EdgeS000G039082P06LogK) = N3.frac (49495175191952439887196004503614399481507601) (50091883858963493275302765008101680050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50091883858963493275302765008101680050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1086413934752 : Int) * 50091883858963493275302765008101680050000000 ≤ (49495175191952439887196004503614399481507601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5193882400899815575527868122872688426725376 rfl
  have hInt18 : (49495175191952439887196004503614399481507601 : Int) * 1099511627776 < ((1086413934752 : Int)+1) * 50091883858963493275302765008101680050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44898001458063677699774896885228991623274623 rfl
  have hBridge19 : (rdn (q11EdgeS000G039082P06LogArgument / pow2z q11EdgeS000G039082P06LogK)) = N3.frac (1086413934752) 1099511627776 := root129_rdn_cert (1086413934752 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082P06LogDown = N3.frac (33950435461) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086413934752 : Int) * 34359738368 = (33950435461 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G039082P06LogArgument / pow2z q11EdgeS000G039082P06LogK)) = q11EdgeS000G039082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082P06LogUp_exact : rup (q11EdgeS000G039082P06LogArgument / pow2z q11EdgeS000G039082P06LogK) = q11EdgeS000G039082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G039082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G039082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P06LogArgument = N3.frac (49495175191952439887196004503614399481507601) (25045941929481746637651382504050840025000000) := rfl
  have hInt10 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50091883858963493275302765008101680050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49495175191952439887196004503614399481507601 : Int) * 1 * (50091883858963493275302765008101680050000000 : Int) = (49495175191952439887196004503614399481507601 : Int) * 25045941929481746637651382504050840025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P06LogArgument / pow2z q11EdgeS000G039082P06LogK) = N3.frac (49495175191952439887196004503614399481507601) (50091883858963493275302765008101680050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50091883858963493275302765008101680050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1086413934753 : Int)-1) * 50091883858963493275302765008101680050000000 < (49495175191952439887196004503614399481507601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5193882400899815575527868122872688426725375 rfl
  have hInt18 : (49495175191952439887196004503614399481507601 : Int) * 1099511627776 ≤ (1086413934753 : Int) * 50091883858963493275302765008101680050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44898001458063677699774896885228991623274624 rfl
  have hBridge19 : (rup (q11EdgeS000G039082P06LogArgument / pow2z q11EdgeS000G039082P06LogK)) = N3.frac (1086413934753) 1099511627776 := root129_rup_cert (1086413934753 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082P06LogUp = N3.frac (1086413934753) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086413934753 : Int) * 1099511627776 = (1086413934753 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G039082P06LogArgument / pow2z q11EdgeS000G039082P06LogK)) = q11EdgeS000G039082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082P06LogY_exact : logCoordinate q11EdgeS000G039082P06LogDown = q11EdgeS000G039082P06LogY := by
  have hBridge1 : q11EdgeS000G039082P06LogDown = N3.frac (33950435461) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((33950435461 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-409302907 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS000G039082P06LogDown - (1 : Rat)) = N3.frac (-409302907) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((33950435461 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (68310173829 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS000G039082P06LogDown + (1 : Rat)) = N3.frac (68310173829) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-409302907 : Int) * 34359738368 * (68310173829 : Int) = (-409302907 : Int) * 34359738368 * (68310173829 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G039082P06LogDown - (1 : Rat)) / (q11EdgeS000G039082P06LogDown + (1 : Rat))) = N3.frac (-409302907) (68310173829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G039082P06LogDown = ((q11EdgeS000G039082P06LogDown - (1 : Rat)) / (q11EdgeS000G039082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G039082P06LogDown = N3.frac (-409302907) (68310173829) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G039082P06LogY = N3.frac (-409302907) (68310173829) := rfl
  have hInt23 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-409302907 : Int) * 68310173829 = (-409302907 : Int) * 68310173829 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G039082P06LogDown = q11EdgeS000G039082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G039082P06LogH0 : Rat := ((283921693701218829221033857035234360388181058559436283775469961793797229940832936144878427581288671962192687844 : Rat) / 283918295881302509064431757146211280078780656858800065683701660586831245642212689217299706471915098119932515795)
def q11EdgeS000G039082P06LogH1 : Rat := ((20281996308085662803596853589599206196886697186597212347625499129212410711481554803068601 : Rat) / 60844678222553888312529618430768513020879634268903676387414194119361173434404231303041995)
def q11EdgeS000G039082P06LogH2 : Rat := ((2607912108152365721008268862927988819008812009798410805636949093664 : Rat) / 13039226149602725219501821321382608264311310668320028033259085400195)
def q11EdgeS000G039082P06LogH3 : Rat := ((79840844087304027130768963890177424267388525 : Rat) / 558870302374152483173989887501676176880622079)
def q11EdgeS000G039082P06LogH4 : Rat := ((1901132818291009984796 : Rat) / 17109692778010053911217)
def q11EdgeS000G039082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082P06LogP1 : Rat := ((167528869678650649 : Rat) / 4666279848548196521241)
def q11EdgeS000G039082P06LogP2 : Rat := ((28065922175806312806738665388121201 : Rat) / 21774167624966979863921683928636734164180081)
def q11EdgeS000G039082P06LogP3 : Rat := ((4701852218601807046967590475631597677493958949309449 : Rat) / 101604359607293962749364841465319025436192031181714504155265600521)
def q11EdgeS000G039082P06LogP4 : Rat := ((787695987578416555590916537035062377827192145848408256511396665682401 : Rat) / 474114375760160168669061961798196205357503643653794880940889824306710442346006997166561)
def q11EdgeS000G039082P06LogP5 : Rat := ((131961818449420567553810207967000699865517796107574040291341087910561575796266466528249 : Rat) / 2212350357516642927774792912827620364250238884614026485847025926650633082926332643251686024456481284051422201)
def q11EdgeS000G039082P06LogP6 : Rat := ((22107414285570735121547362625708056630308644028462346353223599210156732338874962928702840806713960683601 : Rat) / 10323445891208308988244141940267652295396592184842619286794871610798551025577070368580438315249068341773335499978719873146755471441)
theorem q11EdgeS000G039082P06LogH6_exact : hsum (q11EdgeS000G039082P06LogY ^ 2) 6 0 = q11EdgeS000G039082P06LogH6 := by
  have hBridge1 : q11EdgeS000G039082P06LogY = N3.frac (-409302907) (68310173829) := rfl
  have hInt2 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-409302907 : Int) * (-409302907 : Int) * (4666279848548196521241 : Int) = (167528869678650649 : Int) * 68310173829 * 68310173829 := rfl
  have hBridge6 : (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) = N3.frac (167528869678650649) (4666279848548196521241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P06LogY ^ 2) = (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) := pow_two q11EdgeS000G039082P06LogY
  have hBridge8 : (q11EdgeS000G039082P06LogY ^ 2) = N3.frac (167528869678650649) (4666279848548196521241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G039082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G039082P06LogH5_exact : hsum (q11EdgeS000G039082P06LogY ^ 2) 5 1 = q11EdgeS000G039082P06LogH5 := by
  have hBridge1 : q11EdgeS000G039082P06LogY = N3.frac (-409302907) (68310173829) := rfl
  have hInt2 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-409302907 : Int) * (-409302907 : Int) * (4666279848548196521241 : Int) = (167528869678650649 : Int) * 68310173829 * 68310173829 := rfl
  have hBridge6 : (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) = N3.frac (167528869678650649) (4666279848548196521241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P06LogY ^ 2) = (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) := pow_two q11EdgeS000G039082P06LogY
  have hBridge8 : (q11EdgeS000G039082P06LogY ^ 2) = N3.frac (167528869678650649) (4666279848548196521241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (167528869678650649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4666279848548196521241 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G039082P06LogY ^ 2) * q11EdgeS000G039082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082P06LogY ^ 2) * q11EdgeS000G039082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082P06LogY ^ 2) * q11EdgeS000G039082P06LogH6)) = q11EdgeS000G039082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P06LogY ^ 2) 5 0 q11EdgeS000G039082P06LogH6 q11EdgeS000G039082P06LogH5 q11EdgeS000G039082P06LogH6_exact hBridge32
theorem q11EdgeS000G039082P06LogH4_exact : hsum (q11EdgeS000G039082P06LogY ^ 2) 4 2 = q11EdgeS000G039082P06LogH4 := by
  have hBridge1 : q11EdgeS000G039082P06LogY = N3.frac (-409302907) (68310173829) := rfl
  have hInt2 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-409302907 : Int) * (-409302907 : Int) * (4666279848548196521241 : Int) = (167528869678650649 : Int) * 68310173829 * 68310173829 := rfl
  have hBridge6 : (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) = N3.frac (167528869678650649) (4666279848548196521241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P06LogY ^ 2) = (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) := pow_two q11EdgeS000G039082P06LogY
  have hBridge8 : (q11EdgeS000G039082P06LogY ^ 2) = N3.frac (167528869678650649) (4666279848548196521241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P06LogH4 = N3.frac (1901132818291009984796) (17109692778010053911217) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51329078334030161733651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (167528869678650649 : Int) * (1 : Int) * (51329078334030161733651 : Int) = (167528869678650649 : Int) * 4666279848548196521241 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G039082P06LogY ^ 2) * q11EdgeS000G039082P06LogH5) = N3.frac (167528869678650649) (51329078334030161733651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51329078334030161733651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17109692778010053911217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51329078334030161733651 + (167528869678650649 : Int) * 9) * (17109692778010053911217 : Int) = (1901132818291009984796 : Int) * 9 * 51329078334030161733651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082P06LogY ^ 2) * q11EdgeS000G039082P06LogH5)) = N3.frac (1901132818291009984796) (17109692778010053911217) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17109692778010053911217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17109692778010053911217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1901132818291009984796 : Int) * 17109692778010053911217 = (1901132818291009984796 : Int) * 17109692778010053911217 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082P06LogY ^ 2) * q11EdgeS000G039082P06LogH5)) = q11EdgeS000G039082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P06LogY ^ 2) 4 1 q11EdgeS000G039082P06LogH5 q11EdgeS000G039082P06LogH4 q11EdgeS000G039082P06LogH5_exact hBridge32
theorem q11EdgeS000G039082P06LogH3_exact : hsum (q11EdgeS000G039082P06LogY ^ 2) 3 3 = q11EdgeS000G039082P06LogH3 := by
  have hBridge1 : q11EdgeS000G039082P06LogY = N3.frac (-409302907) (68310173829) := rfl
  have hInt2 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-409302907 : Int) * (-409302907 : Int) * (4666279848548196521241 : Int) = (167528869678650649 : Int) * 68310173829 * 68310173829 := rfl
  have hBridge6 : (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) = N3.frac (167528869678650649) (4666279848548196521241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P06LogY ^ 2) = (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) := pow_two q11EdgeS000G039082P06LogY
  have hBridge8 : (q11EdgeS000G039082P06LogY ^ 2) = N3.frac (167528869678650649) (4666279848548196521241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P06LogH3 = N3.frac (79840844087304027130768963890177424267388525) (558870302374152483173989887501676176880622079) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P06LogH4 = N3.frac (1901132818291009984796) (17109692778010053911217) := rfl
  have hInt19 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17109692778010053911217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79838614624878926167712841071668025268660297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (167528869678650649 : Int) * (1901132818291009984796 : Int) * (79838614624878926167712841071668025268660297 : Int) = (318494632157280436588974072771285532604 : Int) * 4666279848548196521241 * 17109692778010053911217 := rfl
  have hBridge23 : ((q11EdgeS000G039082P06LogY ^ 2) * q11EdgeS000G039082P06LogH4) = N3.frac (318494632157280436588974072771285532604) (79838614624878926167712841071668025268660297) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79838614624878926167712841071668025268660297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (558870302374152483173989887501676176880622079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79838614624878926167712841071668025268660297 + (318494632157280436588974072771285532604 : Int) * 7) * (558870302374152483173989887501676176880622079 : Int) = (79840844087304027130768963890177424267388525 : Int) * 7 * 79838614624878926167712841071668025268660297 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082P06LogY ^ 2) * q11EdgeS000G039082P06LogH4)) = N3.frac (79840844087304027130768963890177424267388525) (558870302374152483173989887501676176880622079) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (558870302374152483173989887501676176880622079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (558870302374152483173989887501676176880622079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79840844087304027130768963890177424267388525 : Int) * 558870302374152483173989887501676176880622079 = (79840844087304027130768963890177424267388525 : Int) * 558870302374152483173989887501676176880622079 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082P06LogY ^ 2) * q11EdgeS000G039082P06LogH4)) = q11EdgeS000G039082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P06LogY ^ 2) 3 2 q11EdgeS000G039082P06LogH4 q11EdgeS000G039082P06LogH3 q11EdgeS000G039082P06LogH4_exact hBridge32
theorem q11EdgeS000G039082P06LogH2_exact : hsum (q11EdgeS000G039082P06LogY ^ 2) 2 4 = q11EdgeS000G039082P06LogH2 := by
  have hBridge1 : q11EdgeS000G039082P06LogY = N3.frac (-409302907) (68310173829) := rfl
  have hInt2 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-409302907 : Int) * (-409302907 : Int) * (4666279848548196521241 : Int) = (167528869678650649 : Int) * 68310173829 * 68310173829 := rfl
  have hBridge6 : (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) = N3.frac (167528869678650649) (4666279848548196521241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P06LogY ^ 2) = (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) := pow_two q11EdgeS000G039082P06LogY
  have hBridge8 : (q11EdgeS000G039082P06LogY ^ 2) = N3.frac (167528869678650649) (4666279848548196521241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P06LogH2 = N3.frac (2607912108152365721008268862927988819008812009798410805636949093664) (13039226149602725219501821321382608264311310668320028033259085400195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P06LogH3 = N3.frac (79840844087304027130768963890177424267388525) (558870302374152483173989887501676176880622079) := rfl
  have hInt19 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (558870302374152483173989887501676176880622079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2607845229920545043900364264276521652862262133664005606651817080039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (167528869678650649 : Int) * (79840844087304027130768963890177424267388525 : Int) * (2607845229920545043900364264276521652862262133664005606651817080039 : Int) = (13375646364135421580919730293433229309975226881039797026402725 : Int) * 4666279848548196521241 * 558870302374152483173989887501676176880622079 := rfl
  have hBridge23 : ((q11EdgeS000G039082P06LogY ^ 2) * q11EdgeS000G039082P06LogH3) = N3.frac (13375646364135421580919730293433229309975226881039797026402725) (2607845229920545043900364264276521652862262133664005606651817080039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2607845229920545043900364264276521652862262133664005606651817080039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13039226149602725219501821321382608264311310668320028033259085400195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2607845229920545043900364264276521652862262133664005606651817080039 + (13375646364135421580919730293433229309975226881039797026402725 : Int) * 5) * (13039226149602725219501821321382608264311310668320028033259085400195 : Int) = (2607912108152365721008268862927988819008812009798410805636949093664 : Int) * 5 * 2607845229920545043900364264276521652862262133664005606651817080039 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082P06LogY ^ 2) * q11EdgeS000G039082P06LogH3)) = N3.frac (2607912108152365721008268862927988819008812009798410805636949093664) (13039226149602725219501821321382608264311310668320028033259085400195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13039226149602725219501821321382608264311310668320028033259085400195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13039226149602725219501821321382608264311310668320028033259085400195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2607912108152365721008268862927988819008812009798410805636949093664 : Int) * 13039226149602725219501821321382608264311310668320028033259085400195 = (2607912108152365721008268862927988819008812009798410805636949093664 : Int) * 13039226149602725219501821321382608264311310668320028033259085400195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082P06LogY ^ 2) * q11EdgeS000G039082P06LogH3)) = q11EdgeS000G039082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P06LogY ^ 2) 2 3 q11EdgeS000G039082P06LogH3 q11EdgeS000G039082P06LogH2 q11EdgeS000G039082P06LogH3_exact hBridge32
theorem q11EdgeS000G039082P06LogH1_exact : hsum (q11EdgeS000G039082P06LogY ^ 2) 1 5 = q11EdgeS000G039082P06LogH1 := by
  have hBridge1 : q11EdgeS000G039082P06LogY = N3.frac (-409302907) (68310173829) := rfl
  have hInt2 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-409302907 : Int) * (-409302907 : Int) * (4666279848548196521241 : Int) = (167528869678650649 : Int) * 68310173829 * 68310173829 := rfl
  have hBridge6 : (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) = N3.frac (167528869678650649) (4666279848548196521241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P06LogY ^ 2) = (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) := pow_two q11EdgeS000G039082P06LogY
  have hBridge8 : (q11EdgeS000G039082P06LogY ^ 2) = N3.frac (167528869678650649) (4666279848548196521241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P06LogH1 = N3.frac (20281996308085662803596853589599206196886697186597212347625499129212410711481554803068601) (60844678222553888312529618430768513020879634268903676387414194119361173434404231303041995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P06LogH2 = N3.frac (2607912108152365721008268862927988819008812009798410805636949093664) (13039226149602725219501821321382608264311310668320028033259085400195) := rfl
  have hInt19 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13039226149602725219501821321382608264311310668320028033259085400195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60844678222553888312529618430768513020879634268903676387414194119361173434404231303041995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (167528869678650649 : Int) * (2607912108152365721008268862927988819008812009798410805636949093664 : Int) * (60844678222553888312529618430768513020879634268903676387414194119361173434404231303041995 : Int) = (436900567700032753647446009701856593485763629320218487434422758686233346811035387936 : Int) * 4666279848548196521241 * 13039226149602725219501821321382608264311310668320028033259085400195 := rfl
  have hBridge23 : ((q11EdgeS000G039082P06LogY ^ 2) * q11EdgeS000G039082P06LogH2) = N3.frac (436900567700032753647446009701856593485763629320218487434422758686233346811035387936) (60844678222553888312529618430768513020879634268903676387414194119361173434404231303041995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60844678222553888312529618430768513020879634268903676387414194119361173434404231303041995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (60844678222553888312529618430768513020879634268903676387414194119361173434404231303041995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60844678222553888312529618430768513020879634268903676387414194119361173434404231303041995 + (436900567700032753647446009701856593485763629320218487434422758686233346811035387936 : Int) * 3) * (60844678222553888312529618430768513020879634268903676387414194119361173434404231303041995 : Int) = (20281996308085662803596853589599206196886697186597212347625499129212410711481554803068601 : Int) * 3 * 60844678222553888312529618430768513020879634268903676387414194119361173434404231303041995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082P06LogY ^ 2) * q11EdgeS000G039082P06LogH2)) = N3.frac (20281996308085662803596853589599206196886697186597212347625499129212410711481554803068601) (60844678222553888312529618430768513020879634268903676387414194119361173434404231303041995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60844678222553888312529618430768513020879634268903676387414194119361173434404231303041995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60844678222553888312529618430768513020879634268903676387414194119361173434404231303041995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20281996308085662803596853589599206196886697186597212347625499129212410711481554803068601 : Int) * 60844678222553888312529618430768513020879634268903676387414194119361173434404231303041995 = (20281996308085662803596853589599206196886697186597212347625499129212410711481554803068601 : Int) * 60844678222553888312529618430768513020879634268903676387414194119361173434404231303041995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082P06LogY ^ 2) * q11EdgeS000G039082P06LogH2)) = q11EdgeS000G039082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P06LogY ^ 2) 1 4 q11EdgeS000G039082P06LogH2 q11EdgeS000G039082P06LogH1 q11EdgeS000G039082P06LogH2_exact hBridge32
theorem q11EdgeS000G039082P06LogH0_exact : hsum (q11EdgeS000G039082P06LogY ^ 2) 0 6 = q11EdgeS000G039082P06LogH0 := by
  have hBridge1 : q11EdgeS000G039082P06LogY = N3.frac (-409302907) (68310173829) := rfl
  have hInt2 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-409302907 : Int) * (-409302907 : Int) * (4666279848548196521241 : Int) = (167528869678650649 : Int) * 68310173829 * 68310173829 := rfl
  have hBridge6 : (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) = N3.frac (167528869678650649) (4666279848548196521241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P06LogY ^ 2) = (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) := pow_two q11EdgeS000G039082P06LogY
  have hBridge8 : (q11EdgeS000G039082P06LogY ^ 2) = N3.frac (167528869678650649) (4666279848548196521241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P06LogH0 = N3.frac (283921693701218829221033857035234360388181058559436283775469961793797229940832936144878427581288671962192687844) (283918295881302509064431757146211280078780656858800065683701660586831245642212689217299706471915098119932515795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P06LogH1 = N3.frac (20281996308085662803596853589599206196886697186597212347625499129212410711481554803068601) (60844678222553888312529618430768513020879634268903676387414194119361173434404231303041995) := rfl
  have hInt19 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60844678222553888312529618430768513020879634268903676387414194119361173434404231303041995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (283918295881302509064431757146211280078780656858800065683701660586831245642212689217299706471915098119932515795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (167528869678650649 : Int) * (20281996308085662803596853589599206196886697186597212347625499129212410711481554803068601 : Int) * (283918295881302509064431757146211280078780656858800065683701660586831245642212689217299706471915098119932515795 : Int) = (3397819916320156602099889023080309400401700636218091768301206965984298620246927578721109373573842260172049 : Int) * 4666279848548196521241 * 60844678222553888312529618430768513020879634268903676387414194119361173434404231303041995 := rfl
  have hBridge23 : ((q11EdgeS000G039082P06LogY ^ 2) * q11EdgeS000G039082P06LogH1) = N3.frac (3397819916320156602099889023080309400401700636218091768301206965984298620246927578721109373573842260172049) (283918295881302509064431757146211280078780656858800065683701660586831245642212689217299706471915098119932515795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (283918295881302509064431757146211280078780656858800065683701660586831245642212689217299706471915098119932515795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (283918295881302509064431757146211280078780656858800065683701660586831245642212689217299706471915098119932515795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 283918295881302509064431757146211280078780656858800065683701660586831245642212689217299706471915098119932515795 + (3397819916320156602099889023080309400401700636218091768301206965984298620246927578721109373573842260172049 : Int) * 1) * (283918295881302509064431757146211280078780656858800065683701660586831245642212689217299706471915098119932515795 : Int) = (283921693701218829221033857035234360388181058559436283775469961793797229940832936144878427581288671962192687844 : Int) * 1 * 283918295881302509064431757146211280078780656858800065683701660586831245642212689217299706471915098119932515795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082P06LogY ^ 2) * q11EdgeS000G039082P06LogH1)) = N3.frac (283921693701218829221033857035234360388181058559436283775469961793797229940832936144878427581288671962192687844) (283918295881302509064431757146211280078780656858800065683701660586831245642212689217299706471915098119932515795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (283918295881302509064431757146211280078780656858800065683701660586831245642212689217299706471915098119932515795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (283918295881302509064431757146211280078780656858800065683701660586831245642212689217299706471915098119932515795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283921693701218829221033857035234360388181058559436283775469961793797229940832936144878427581288671962192687844 : Int) * 283918295881302509064431757146211280078780656858800065683701660586831245642212689217299706471915098119932515795 = (283921693701218829221033857035234360388181058559436283775469961793797229940832936144878427581288671962192687844 : Int) * 283918295881302509064431757146211280078780656858800065683701660586831245642212689217299706471915098119932515795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082P06LogY ^ 2) * q11EdgeS000G039082P06LogH1)) = q11EdgeS000G039082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P06LogY ^ 2) 0 5 q11EdgeS000G039082P06LogH1 q11EdgeS000G039082P06LogH0 q11EdgeS000G039082P06LogH1_exact hBridge32
theorem q11EdgeS000G039082P06LogP0_exact : (q11EdgeS000G039082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G039082P06LogP0 := by
  have hBridge1 : q11EdgeS000G039082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G039082P06LogP1_exact : (q11EdgeS000G039082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G039082P06LogP1 := by
  have hBridge1 : q11EdgeS000G039082P06LogP1 = N3.frac (167528869678650649) (4666279848548196521241) := rfl
  have hBridge2 : q11EdgeS000G039082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082P06LogY = N3.frac (-409302907) (68310173829) := rfl
  have hInt4 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-409302907 : Int) * (-409302907 : Int) * (4666279848548196521241 : Int) = (167528869678650649 : Int) * 68310173829 * 68310173829 := rfl
  have hBridge8 : (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) = N3.frac (167528869678650649) (4666279848548196521241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P06LogY ^ 2) = (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) := pow_two q11EdgeS000G039082P06LogY
  have hBridge10 : (q11EdgeS000G039082P06LogY ^ 2) = N3.frac (167528869678650649) (4666279848548196521241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (167528869678650649 : Int) * (4666279848548196521241 : Int) = (167528869678650649 : Int) * 1 * 4666279848548196521241 := rfl
  have hBridge15 : (q11EdgeS000G039082P06LogP0 * (q11EdgeS000G039082P06LogY ^ 2)) = N3.frac (167528869678650649) (4666279848548196521241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167528869678650649 : Int) * 4666279848548196521241 = (167528869678650649 : Int) * 4666279848548196521241 := rfl
  have hBridge19 : (q11EdgeS000G039082P06LogP0 * (q11EdgeS000G039082P06LogY ^ 2)) = q11EdgeS000G039082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P06LogY ^ 2) 0 q11EdgeS000G039082P06LogP0 q11EdgeS000G039082P06LogP1 q11EdgeS000G039082P06LogP0_exact hBridge19
theorem q11EdgeS000G039082P06LogP2_exact : (q11EdgeS000G039082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G039082P06LogP2 := by
  have hBridge1 : q11EdgeS000G039082P06LogP2 = N3.frac (28065922175806312806738665388121201) (21774167624966979863921683928636734164180081) := rfl
  have hBridge2 : q11EdgeS000G039082P06LogP1 = N3.frac (167528869678650649) (4666279848548196521241) := rfl
  have hBridge3 : q11EdgeS000G039082P06LogY = N3.frac (-409302907) (68310173829) := rfl
  have hInt4 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-409302907 : Int) * (-409302907 : Int) * (4666279848548196521241 : Int) = (167528869678650649 : Int) * 68310173829 * 68310173829 := rfl
  have hBridge8 : (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) = N3.frac (167528869678650649) (4666279848548196521241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P06LogY ^ 2) = (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) := pow_two q11EdgeS000G039082P06LogY
  have hBridge10 : (q11EdgeS000G039082P06LogY ^ 2) = N3.frac (167528869678650649) (4666279848548196521241) := hBridge9.trans hBridge8
  have hInt11 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21774167624966979863921683928636734164180081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (167528869678650649 : Int) * (167528869678650649 : Int) * (21774167624966979863921683928636734164180081 : Int) = (28065922175806312806738665388121201 : Int) * 4666279848548196521241 * 4666279848548196521241 := rfl
  have hBridge15 : (q11EdgeS000G039082P06LogP1 * (q11EdgeS000G039082P06LogY ^ 2)) = N3.frac (28065922175806312806738665388121201) (21774167624966979863921683928636734164180081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21774167624966979863921683928636734164180081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21774167624966979863921683928636734164180081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28065922175806312806738665388121201 : Int) * 21774167624966979863921683928636734164180081 = (28065922175806312806738665388121201 : Int) * 21774167624966979863921683928636734164180081 := rfl
  have hBridge19 : (q11EdgeS000G039082P06LogP1 * (q11EdgeS000G039082P06LogY ^ 2)) = q11EdgeS000G039082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P06LogY ^ 2) 1 q11EdgeS000G039082P06LogP1 q11EdgeS000G039082P06LogP2 q11EdgeS000G039082P06LogP1_exact hBridge19
theorem q11EdgeS000G039082P06LogP3_exact : (q11EdgeS000G039082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G039082P06LogP3 := by
  have hBridge1 : q11EdgeS000G039082P06LogP3 = N3.frac (4701852218601807046967590475631597677493958949309449) (101604359607293962749364841465319025436192031181714504155265600521) := rfl
  have hBridge2 : q11EdgeS000G039082P06LogP2 = N3.frac (28065922175806312806738665388121201) (21774167624966979863921683928636734164180081) := rfl
  have hBridge3 : q11EdgeS000G039082P06LogY = N3.frac (-409302907) (68310173829) := rfl
  have hInt4 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-409302907 : Int) * (-409302907 : Int) * (4666279848548196521241 : Int) = (167528869678650649 : Int) * 68310173829 * 68310173829 := rfl
  have hBridge8 : (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) = N3.frac (167528869678650649) (4666279848548196521241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P06LogY ^ 2) = (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) := pow_two q11EdgeS000G039082P06LogY
  have hBridge10 : (q11EdgeS000G039082P06LogY ^ 2) = N3.frac (167528869678650649) (4666279848548196521241) := hBridge9.trans hBridge8
  have hInt11 : (21774167624966979863921683928636734164180081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (101604359607293962749364841465319025436192031181714504155265600521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28065922175806312806738665388121201 : Int) * (167528869678650649 : Int) * (101604359607293962749364841465319025436192031181714504155265600521 : Int) = (4701852218601807046967590475631597677493958949309449 : Int) * 21774167624966979863921683928636734164180081 * 4666279848548196521241 := rfl
  have hBridge15 : (q11EdgeS000G039082P06LogP2 * (q11EdgeS000G039082P06LogY ^ 2)) = N3.frac (4701852218601807046967590475631597677493958949309449) (101604359607293962749364841465319025436192031181714504155265600521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101604359607293962749364841465319025436192031181714504155265600521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (101604359607293962749364841465319025436192031181714504155265600521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4701852218601807046967590475631597677493958949309449 : Int) * 101604359607293962749364841465319025436192031181714504155265600521 = (4701852218601807046967590475631597677493958949309449 : Int) * 101604359607293962749364841465319025436192031181714504155265600521 := rfl
  have hBridge19 : (q11EdgeS000G039082P06LogP2 * (q11EdgeS000G039082P06LogY ^ 2)) = q11EdgeS000G039082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P06LogY ^ 2) 2 q11EdgeS000G039082P06LogP2 q11EdgeS000G039082P06LogP3 q11EdgeS000G039082P06LogP2_exact hBridge19
theorem q11EdgeS000G039082P06LogP4_exact : (q11EdgeS000G039082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G039082P06LogP4 := by
  have hBridge1 : q11EdgeS000G039082P06LogP4 = N3.frac (787695987578416555590916537035062377827192145848408256511396665682401) (474114375760160168669061961798196205357503643653794880940889824306710442346006997166561) := rfl
  have hBridge2 : q11EdgeS000G039082P06LogP3 = N3.frac (4701852218601807046967590475631597677493958949309449) (101604359607293962749364841465319025436192031181714504155265600521) := rfl
  have hBridge3 : q11EdgeS000G039082P06LogY = N3.frac (-409302907) (68310173829) := rfl
  have hInt4 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-409302907 : Int) * (-409302907 : Int) * (4666279848548196521241 : Int) = (167528869678650649 : Int) * 68310173829 * 68310173829 := rfl
  have hBridge8 : (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) = N3.frac (167528869678650649) (4666279848548196521241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P06LogY ^ 2) = (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) := pow_two q11EdgeS000G039082P06LogY
  have hBridge10 : (q11EdgeS000G039082P06LogY ^ 2) = N3.frac (167528869678650649) (4666279848548196521241) := hBridge9.trans hBridge8
  have hInt11 : (101604359607293962749364841465319025436192031181714504155265600521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (474114375760160168669061961798196205357503643653794880940889824306710442346006997166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4701852218601807046967590475631597677493958949309449 : Int) * (167528869678650649 : Int) * (474114375760160168669061961798196205357503643653794880940889824306710442346006997166561 : Int) = (787695987578416555590916537035062377827192145848408256511396665682401 : Int) * 101604359607293962749364841465319025436192031181714504155265600521 * 4666279848548196521241 := rfl
  have hBridge15 : (q11EdgeS000G039082P06LogP3 * (q11EdgeS000G039082P06LogY ^ 2)) = N3.frac (787695987578416555590916537035062377827192145848408256511396665682401) (474114375760160168669061961798196205357503643653794880940889824306710442346006997166561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (474114375760160168669061961798196205357503643653794880940889824306710442346006997166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (474114375760160168669061961798196205357503643653794880940889824306710442346006997166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (787695987578416555590916537035062377827192145848408256511396665682401 : Int) * 474114375760160168669061961798196205357503643653794880940889824306710442346006997166561 = (787695987578416555590916537035062377827192145848408256511396665682401 : Int) * 474114375760160168669061961798196205357503643653794880940889824306710442346006997166561 := rfl
  have hBridge19 : (q11EdgeS000G039082P06LogP3 * (q11EdgeS000G039082P06LogY ^ 2)) = q11EdgeS000G039082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P06LogY ^ 2) 3 q11EdgeS000G039082P06LogP3 q11EdgeS000G039082P06LogP4 q11EdgeS000G039082P06LogP3_exact hBridge19
theorem q11EdgeS000G039082P06LogP5_exact : (q11EdgeS000G039082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G039082P06LogP5 := by
  have hBridge1 : q11EdgeS000G039082P06LogP5 = N3.frac (131961818449420567553810207967000699865517796107574040291341087910561575796266466528249) (2212350357516642927774792912827620364250238884614026485847025926650633082926332643251686024456481284051422201) := rfl
  have hBridge2 : q11EdgeS000G039082P06LogP4 = N3.frac (787695987578416555590916537035062377827192145848408256511396665682401) (474114375760160168669061961798196205357503643653794880940889824306710442346006997166561) := rfl
  have hBridge3 : q11EdgeS000G039082P06LogY = N3.frac (-409302907) (68310173829) := rfl
  have hInt4 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-409302907 : Int) * (-409302907 : Int) * (4666279848548196521241 : Int) = (167528869678650649 : Int) * 68310173829 * 68310173829 := rfl
  have hBridge8 : (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) = N3.frac (167528869678650649) (4666279848548196521241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P06LogY ^ 2) = (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) := pow_two q11EdgeS000G039082P06LogY
  have hBridge10 : (q11EdgeS000G039082P06LogY ^ 2) = N3.frac (167528869678650649) (4666279848548196521241) := hBridge9.trans hBridge8
  have hInt11 : (474114375760160168669061961798196205357503643653794880940889824306710442346006997166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2212350357516642927774792912827620364250238884614026485847025926650633082926332643251686024456481284051422201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (787695987578416555590916537035062377827192145848408256511396665682401 : Int) * (167528869678650649 : Int) * (2212350357516642927774792912827620364250238884614026485847025926650633082926332643251686024456481284051422201 : Int) = (131961818449420567553810207967000699865517796107574040291341087910561575796266466528249 : Int) * 474114375760160168669061961798196205357503643653794880940889824306710442346006997166561 * 4666279848548196521241 := rfl
  have hBridge15 : (q11EdgeS000G039082P06LogP4 * (q11EdgeS000G039082P06LogY ^ 2)) = N3.frac (131961818449420567553810207967000699865517796107574040291341087910561575796266466528249) (2212350357516642927774792912827620364250238884614026485847025926650633082926332643251686024456481284051422201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2212350357516642927774792912827620364250238884614026485847025926650633082926332643251686024456481284051422201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2212350357516642927774792912827620364250238884614026485847025926650633082926332643251686024456481284051422201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (131961818449420567553810207967000699865517796107574040291341087910561575796266466528249 : Int) * 2212350357516642927774792912827620364250238884614026485847025926650633082926332643251686024456481284051422201 = (131961818449420567553810207967000699865517796107574040291341087910561575796266466528249 : Int) * 2212350357516642927774792912827620364250238884614026485847025926650633082926332643251686024456481284051422201 := rfl
  have hBridge19 : (q11EdgeS000G039082P06LogP4 * (q11EdgeS000G039082P06LogY ^ 2)) = q11EdgeS000G039082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P06LogY ^ 2) 4 q11EdgeS000G039082P06LogP4 q11EdgeS000G039082P06LogP5 q11EdgeS000G039082P06LogP4_exact hBridge19
theorem q11EdgeS000G039082P06LogP6_exact : (q11EdgeS000G039082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G039082P06LogP6 := by
  have hBridge1 : q11EdgeS000G039082P06LogP6 = N3.frac (22107414285570735121547362625708056630308644028462346353223599210156732338874962928702840806713960683601) (10323445891208308988244141940267652295396592184842619286794871610798551025577070368580438315249068341773335499978719873146755471441) := rfl
  have hBridge2 : q11EdgeS000G039082P06LogP5 = N3.frac (131961818449420567553810207967000699865517796107574040291341087910561575796266466528249) (2212350357516642927774792912827620364250238884614026485847025926650633082926332643251686024456481284051422201) := rfl
  have hBridge3 : q11EdgeS000G039082P06LogY = N3.frac (-409302907) (68310173829) := rfl
  have hInt4 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-409302907 : Int) * (-409302907 : Int) * (4666279848548196521241 : Int) = (167528869678650649 : Int) * 68310173829 * 68310173829 := rfl
  have hBridge8 : (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) = N3.frac (167528869678650649) (4666279848548196521241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P06LogY ^ 2) = (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) := pow_two q11EdgeS000G039082P06LogY
  have hBridge10 : (q11EdgeS000G039082P06LogY ^ 2) = N3.frac (167528869678650649) (4666279848548196521241) := hBridge9.trans hBridge8
  have hInt11 : (2212350357516642927774792912827620364250238884614026485847025926650633082926332643251686024456481284051422201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10323445891208308988244141940267652295396592184842619286794871610798551025577070368580438315249068341773335499978719873146755471441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131961818449420567553810207967000699865517796107574040291341087910561575796266466528249 : Int) * (167528869678650649 : Int) * (10323445891208308988244141940267652295396592184842619286794871610798551025577070368580438315249068341773335499978719873146755471441 : Int) = (22107414285570735121547362625708056630308644028462346353223599210156732338874962928702840806713960683601 : Int) * 2212350357516642927774792912827620364250238884614026485847025926650633082926332643251686024456481284051422201 * 4666279848548196521241 := rfl
  have hBridge15 : (q11EdgeS000G039082P06LogP5 * (q11EdgeS000G039082P06LogY ^ 2)) = N3.frac (22107414285570735121547362625708056630308644028462346353223599210156732338874962928702840806713960683601) (10323445891208308988244141940267652295396592184842619286794871610798551025577070368580438315249068341773335499978719873146755471441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10323445891208308988244141940267652295396592184842619286794871610798551025577070368580438315249068341773335499978719873146755471441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10323445891208308988244141940267652295396592184842619286794871610798551025577070368580438315249068341773335499978719873146755471441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22107414285570735121547362625708056630308644028462346353223599210156732338874962928702840806713960683601 : Int) * 10323445891208308988244141940267652295396592184842619286794871610798551025577070368580438315249068341773335499978719873146755471441 = (22107414285570735121547362625708056630308644028462346353223599210156732338874962928702840806713960683601 : Int) * 10323445891208308988244141940267652295396592184842619286794871610798551025577070368580438315249068341773335499978719873146755471441 := rfl
  have hBridge19 : (q11EdgeS000G039082P06LogP5 * (q11EdgeS000G039082P06LogY ^ 2)) = q11EdgeS000G039082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P06LogY ^ 2) 5 q11EdgeS000G039082P06LogP5 q11EdgeS000G039082P06LogP6 q11EdgeS000G039082P06LogP5_exact hBridge19
def q11EdgeS000G039082P06LogPositive : QI := ⟨((187236763733 : Rat) / 274877906944), ((374473527467 : Rat) / 549755813888)⟩
theorem q11EdgeS000G039082P06LogPositive_exact : logPos q11EdgeS000G039082P06LogArgument q11EdgeS000G039082P06LogK = q11EdgeS000G039082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G039082P06LogArgument q11EdgeS000G039082P06LogK q11EdgeS000G039082P06LogDown q11EdgeS000G039082P06LogUp q11EdgeS000G039082P06LogY q11EdgeS000G039082P06LogH0 q11EdgeS000G039082P06LogP6 q11EdgeS000G039082P06LogPositive
    q11EdgeS000G039082P06LogDown_exact q11EdgeS000G039082P06LogUp_exact q11EdgeS000G039082P06LogY_exact q11EdgeS000G039082P06LogH0_exact q11EdgeS000G039082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P06LogDown = N3.frac (33950435461) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G039082P06LogUp = N3.frac (1086413934753) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G039082P06LogY = N3.frac (-409302907) (68310173829) := rfl
  have hBridge7 : q11EdgeS000G039082P06LogH0 = N3.frac (283921693701218829221033857035234360388181058559436283775469961793797229940832936144878427581288671962192687844) (283918295881302509064431757146211280078780656858800065683701660586831245642212689217299706471915098119932515795) := rfl
  have hBridge8 : q11EdgeS000G039082P06LogP6 = N3.frac (22107414285570735121547362625708056630308644028462346353223599210156732338874962928702840806713960683601) (10323445891208308988244141940267652295396592184842619286794871610798551025577070368580438315249068341773335499978719873146755471441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (33950435461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33950435460 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G039082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (68310173829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68310173828 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-409302907 : Int) * 1 < (0 : Int) * 68310173829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409302906 rfl
  have hBridge16 : q11EdgeS000G039082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G039082P06LogY) = N3.frac (409302907) (68310173829) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-409302907) (68310173829))
  have hInt18 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (283918295881302509064431757146211280078780656858800065683701660586831245642212689217299706471915098119932515795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19394508144885229145125181491765605510942111484387433595210278166862400538108147540623296903087196659102181243705738129055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-409302907 : Int) * (283921693701218829221033857035234360388181058559436283775469961793797229940832936144878427581288671962192687844 : Int) * (19394508144885229145125181491765605510942111484387433595210278166862400538108147540623296903087196659102181243705738129055 : Int) = (-116209974592272456243305703229943825133168155710714503230576790653380140783330358765444113570610432240294861228692762508 : Int) * 68310173829 * 283918295881302509064431757146211280078780656858800065683701660586831245642212689217299706471915098119932515795 := rfl
  have hBridge22 : (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogH0) = N3.frac (-116209974592272456243305703229943825133168155710714503230576790653380140783330358765444113570610432240294861228692762508) (19394508144885229145125181491765605510942111484387433595210278166862400538108147540623296903087196659102181243705738129055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19394508144885229145125181491765605510942111484387433595210278166862400538108147540623296903087196659102181243705738129055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19394508144885229145125181491765605510942111484387433595210278166862400538108147540623296903087196659102181243705738129055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-116209974592272456243305703229943825133168155710714503230576790653380140783330358765444113570610432240294861228692762508 : Int) * (19394508144885229145125181491765605510942111484387433595210278166862400538108147540623296903087196659102181243705738129055 : Int) = (-232419949184544912486611406459887650266336311421429006461153581306760281566660717530888227141220864480589722457385525016 : Int) * 1 * 19394508144885229145125181491765605510942111484387433595210278166862400538108147540623296903087196659102181243705738129055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogH0)) = N3.frac (-232419949184544912486611406459887650266336311421429006461153581306760281566660717530888227141220864480589722457385525016) (19394508144885229145125181491765605510942111484387433595210278166862400538108147540623296903087196659102181243705738129055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10323445891208308988244141940267652295396592184842619286794871610798551025577070368580438315249068341773335499978719873146755471441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (705196383342715409836100453430632663084272068640822222488625683999386254058495901914294841283675759856837330120682980335551695481491555117589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (409302907 : Int) * (22107414285570735121547362625708056630308644028462346353223599210156732338874962928702840806713960683601 : Int) * (705196383342715409836100453430632663084272068640822222488625683999386254058495901914294841283675759856837330120682980335551695481491555117589 : Int) = (9048628933337430039376333860885460512105952308077829102415267977720054471922431436235306481346249225281596528107 : Int) * 68310173829 * 10323445891208308988244141940267652295396592184842619286794871610798551025577070368580438315249068341773335499978719873146755471441 := rfl
  have hBridge32 : ((-q11EdgeS000G039082P06LogY) * q11EdgeS000G039082P06LogP6) = N3.frac (9048628933337430039376333860885460512105952308077829102415267977720054471922431436235306481346249225281596528107) (705196383342715409836100453430632663084272068640822222488625683999386254058495901914294841283675759856837330120682980335551695481491555117589) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (68310173829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-409302907 : Int) * (-409302907 : Int) * (4666279848548196521241 : Int) = (167528869678650649 : Int) * 68310173829 * 68310173829 := rfl
  have hBridge37 : (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) = N3.frac (167528869678650649) (4666279848548196521241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G039082P06LogY ^ 2) = (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogY) := pow_two q11EdgeS000G039082P06LogY
  have hBridge39 : (q11EdgeS000G039082P06LogY ^ 2) = N3.frac (167528869678650649) (4666279848548196521241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4666279848548196521241 - (167528869678650649 : Int) * 1) * (4666279848548196521241 : Int) = (4666112319678517870592 : Int) * 1 * 4666279848548196521241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G039082P06LogY ^ 2)) = N3.frac (4666112319678517870592) (4666279848548196521241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (705196383342715409836100453430632663084272068640822222488625683999386254058495901914294841283675759856837330120682980335551695481491555117589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4666279848548196521241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (705171065368475259139115641960695612609129384364998870448612738023578692683351595827728211704097652155753072070588320366180833508490758586368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4666112319678517870592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9048628933337430039376333860885460512105952308077829102415267977720054471922431436235306481346249225281596528107 : Int) * 4666279848548196521241 * (705171065368475259139115641960695612609129384364998870448612738023578692683351595827728211704097652155753072070588320366180833508490758586368 : Int) = (9048628933337430039376333860885460512105952308077829102415267977720054471922431436235306481346249225281596528107 : Int) * 705196383342715409836100453430632663084272068640822222488625683999386254058495901914294841283675759856837330120682980335551695481491555117589 * (4666112319678517870592 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G039082P06LogY) * q11EdgeS000G039082P06LogP6) / ((1 : Rat) - (q11EdgeS000G039082P06LogY ^ 2))) = N3.frac (9048628933337430039376333860885460512105952308077829102415267977720054471922431436235306481346249225281596528107) (705171065368475259139115641960695612609129384364998870448612738023578692683351595827728211704097652155753072070588320366180833508490758586368) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (705171065368475259139115641960695612609129384364998870448612738023578692683351595827728211704097652155753072070588320366180833508490758586368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (352585532684237629569557820980347806304564692182499435224306369011789346341675797913864105852048826077876536035294160183090416754245379293184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9048628933337430039376333860885460512105952308077829102415267977720054471922431436235306481346249225281596528107 : Int) * (352585532684237629569557820980347806304564692182499435224306369011789346341675797913864105852048826077876536035294160183090416754245379293184 : Int) = (9048628933337430039376333860885460512105952308077829102415267977720054471922431436235306481346249225281596528107 : Int) * 1 * 705171065368475259139115641960695612609129384364998870448612738023578692683351595827728211704097652155753072070588320366180833508490758586368 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G039082P06LogY) * q11EdgeS000G039082P06LogP6) / ((1 : Rat) - (q11EdgeS000G039082P06LogY ^ 2)))) = N3.frac (9048628933337430039376333860885460512105952308077829102415267977720054471922431436235306481346249225281596528107) (352585532684237629569557820980347806304564692182499435224306369011789346341675797913864105852048826077876536035294160183090416754245379293184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G039082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G039082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G039082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G039082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1086413934753 : Int) * 34359738368 - (33950435461 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS000G039082P06LogUp - q11EdgeS000G039082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1086413934752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (33950435461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (1086413934752 : Int) = (1 : Int) * 1099511627776 * (33950435461 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G039082P06LogUp - q11EdgeS000G039082P06LogDown) / q11EdgeS000G039082P06LogDown) = N3.frac (1) (1086413934752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (19394508144885229145125181491765605510942111484387433595210278166862400538108147540623296903087196659102181243705738129055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (352585532684237629569557820980347806304564692182499435224306369011789346341675797913864105852048826077876536035294160183090416754245379293184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (135745430083431487384279761077433905427257406490262282561357952069538898341545182196837680753038798039982466373588251670489810450384471027875840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-232419949184544912486611406459887650266336311421429006461153581306760281566660717530888227141220864480589722457385525016 : Int) * 352585532684237629569557820980347806304564692182499435224306369011789346341675797913864105852048826077876536035294160183090416754245379293184 - (9048628933337430039376333860885460512105952308077829102415267977720054471922431436235306481346249225281596528107 : Int) * 19394508144885229145125181491765605510942111484387433595210278166862400538108147540623296903087196659102181243705738129055) * (135745430083431487384279761077433905427257406490262282561357952069538898341545182196837680753038798039982466373588251670489810450384471027875840 : Int) = (-1626746382343590164349529004141822900561895548024123371419874945463041246641327079550482870574591840168534764417186041429744621735605063415403 : Int) * 19394508144885229145125181491765605510942111484387433595210278166862400538108147540623296903087196659102181243705738129055 * 352585532684237629569557820980347806304564692182499435224306369011789346341675797913864105852048826077876536035294160183090416754245379293184 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P06LogY) * q11EdgeS000G039082P06LogP6) / ((1 : Rat) - (q11EdgeS000G039082P06LogY ^ 2))))) = N3.frac (-1626746382343590164349529004141822900561895548024123371419874945463041246641327079550482870574591840168534764417186041429744621735605063415403) (135745430083431487384279761077433905427257406490262282561357952069538898341545182196837680753038798039982466373588251670489810450384471027875840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G039082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (135745430083431487384279761077433905427257406490262282561357952069538898341545182196837680753038798039982466373588251670489810450384471027875840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (12945693024008892763545967204802885573125591897035816436897082526162996133951681346591728282264594844816443097456765334176045460737654784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1626746382343590164349529004141822900561895548024123371419874945463041246641327079550482870574591840168534764417186041429744621735605063415403 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 135745430083431487384279761077433905427257406490262282561357952069538898341545182196837680753038798039982466373588251670489810450384471027875840) * (12945693024008892763545967204802885573125591897035816436897082526162996133951681346591728282264594844816443097456765334176045460737654784000000000000000000000 : Int) = (8818131995571530045440707020403510387508662449421619349407522612420775585019951509012945714209408035280209959352883563605711766135349749177422489399624754053 : Int) * 135745430083431487384279761077433905427257406490262282561357952069538898341545182196837680753038798039982466373588251670489810450384471027875840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P06LogY) * q11EdgeS000G039082P06LogP6) / ((1 : Rat) - (q11EdgeS000G039082P06LogY ^ 2))))) + ((q11EdgeS000G039082P06LogK : Rat) * L2.lo)) = N3.frac (8818131995571530045440707020403510387508662449421619349407522612420775585019951509012945714209408035280209959352883563605711766135349749177422489399624754053) (12945693024008892763545967204802885573125591897035816436897082526162996133951681346591728282264594844816443097456765334176045460737654784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (19394508144885229145125181491765605510942111484387433595210278166862400538108147540623296903087196659102181243705738129055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (352585532684237629569557820980347806304564692182499435224306369011789346341675797913864105852048826077876536035294160183090416754245379293184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (135745430083431487384279761077433905427257406490262282561357952069538898341545182196837680753038798039982466373588251670489810450384471027875840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-232419949184544912486611406459887650266336311421429006461153581306760281566660717530888227141220864480589722457385525016 : Int) * 352585532684237629569557820980347806304564692182499435224306369011789346341675797913864105852048826077876536035294160183090416754245379293184 + (9048628933337430039376333860885460512105952308077829102415267977720054471922431436235306481346249225281596528107 : Int) * 19394508144885229145125181491765605510942111484387433595210278166862400538108147540623296903087196659102181243705738129055) * (135745430083431487384279761077433905427257406490262282561357952069538898341545182196837680753038798039982466373588251670489810450384471027875840 : Int) = (-1626746382343590164349528997174378621892074417704346298538070351141457969421398670690726527730149896788262558516000050793132718268775736773013 : Int) * 19394508144885229145125181491765605510942111484387433595210278166862400538108147540623296903087196659102181243705738129055 * 352585532684237629569557820980347806304564692182499435224306369011789346341675797913864105852048826077876536035294160183090416754245379293184 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P06LogY) * q11EdgeS000G039082P06LogP6) / ((1 : Rat) - (q11EdgeS000G039082P06LogY ^ 2))))) = N3.frac (-1626746382343590164349528997174378621892074417704346298538070351141457969421398670690726527730149896788262558516000050793132718268775736773013) (135745430083431487384279761077433905427257406490262282561357952069538898341545182196837680753038798039982466373588251670489810450384471027875840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (135745430083431487384279761077433905427257406490262282561357952069538898341545182196837680753038798039982466373588251670489810450384471027875840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1086413934752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (135745430083431487384279761077433905427257406490262282561357952069538898341545182196837680753038798039982466373588251670489810450384471027875840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1626746382343590164349528997174378621892074417704346298538070351141457969421398670690726527730149896788262558516000050793132718268775736773013 : Int) * 1086413934752 + (1 : Int) * 135745430083431487384279761077433905427257406490262282561357952069538898341545182196837680753038798039982466373588251670489810450384471027875840) * (135745430083431487384279761077433905427257406490262282561357952069538898341545182196837680753038798039982466373588251670489810450384471027875840 : Int) = (-1626746382218641997043097463896710583392277764253645690076125288314258198966793408825885584632970059306576171885253557047161591601028558195093 : Int) * 135745430083431487384279761077433905427257406490262282561357952069538898341545182196837680753038798039982466373588251670489810450384471027875840 * 1086413934752 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P06LogY) * q11EdgeS000G039082P06LogP6) / ((1 : Rat) - (q11EdgeS000G039082P06LogY ^ 2))))) + ((q11EdgeS000G039082P06LogUp - q11EdgeS000G039082P06LogDown) / q11EdgeS000G039082P06LogDown)) = N3.frac (-1626746382218641997043097463896710583392277764253645690076125288314258198966793408825885584632970059306576171885253557047161591601028558195093) (135745430083431487384279761077433905427257406490262282561357952069538898341545182196837680753038798039982466373588251670489810450384471027875840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G039082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (135745430083431487384279761077433905427257406490262282561357952069538898341545182196837680753038798039982466373588251670489810450384471027875840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (12945693024008892763545967204802885573125591897035816436897082526162996133951681346591728282264594844816443097456765334176045460737654784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1626746382218641997043097463896710583392277764253645690076125288314258198966793408825885584632970059306576171885253557047161591601028558195093 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 135745430083431487384279761077433905427257406490262282561357952069538898341545182196837680753038798039982466373588251670489810450384471027875840) * (12945693024008892763545967204802885573125591897035816436897082526162996133951681346591728282264594844816443097456765334176045460737654784000000000000000000000 : Int) = (8818131995583446031257870198878751457736657134103312577821200501638061249600858531755611594821129738147603097597986568292312021768528913767380662240733502587 : Int) * 135745430083431487384279761077433905427257406490262282561357952069538898341545182196837680753038798039982466373588251670489810450384471027875840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P06LogY) * q11EdgeS000G039082P06LogP6) / ((1 : Rat) - (q11EdgeS000G039082P06LogY ^ 2))))) + ((q11EdgeS000G039082P06LogUp - q11EdgeS000G039082P06LogDown) / q11EdgeS000G039082P06LogDown)) + ((q11EdgeS000G039082P06LogK : Rat) * L2.hi)) = N3.frac (8818131995583446031257870198878751457736657134103312577821200501638061249600858531755611594821129738147603097597986568292312021768528913767380662240733502587) (12945693024008892763545967204802885573125591897035816436897082526162996133951681346591728282264594844816443097456765334176045460737654784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12945693024008892763545967204802885573125591897035816436897082526162996133951681346591728282264594844816443097456765334176045460737654784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (748947054932 : Int) * 12945693024008892763545967204802885573125591897035816436897082526162996133951681346591728282264594844816443097456765334176045460737654784000000000000000000000 ≤ (8818131995571530045440707020403510387508662449421619349407522612420775585019951509012945714209408035280209959352883563605711766135349749177422489399624754053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9282820269444236053597314946371009619794259656695510409560126605272045391816624493069605204853064719331546389331719192940648699840523659851518292397683376128 rfl
  have hInt115 : (8818131995571530045440707020403510387508662449421619349407522612420775585019951509012945714209408035280209959352883563605711766135349749177422489399624754053 : Int) * 1099511627776 < ((748947054932 : Int)+1) * 12945693024008892763545967204802885573125591897035816436897082526162996133951681346591728282264594844816443097456765334176045460737654784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3662872754564656709948652258431875953331332240340306027336955920890950742135056853522123077411530125484896708125046141235396760897131124148481707602316623871 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P06LogY) * q11EdgeS000G039082P06LogP6) / ((1 : Rat) - (q11EdgeS000G039082P06LogY ^ 2))))) + ((q11EdgeS000G039082P06LogK : Rat) * L2.lo))) = N3.frac (748947054932) 1099511627776 := root129_rdn_cert (748947054932 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12945693024008892763545967204802885573125591897035816436897082526162996133951681346591728282264594844816443097456765334176045460737654784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((748947054934 : Int)-1) * 12945693024008892763545967204802885573125591897035816436897082526162996133951681346591728282264594844816443097456765334176045460737654784000000000000000000000 < (8818131995583446031257870198878751457736657134103312577821200501638061249600858531755611594821129738147603097597986568292312021768528913767380662240733502587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9438892207820159173973662581958891245313041760659244248900603698852078684163357503568485068222505980121308035627357665419140051255599080133753001650277056511 rfl
  have hInt119 : (8818131995583446031257870198878751457736657134103312577821200501638061249600858531755611594821129738147603097597986568292312021768528913767380662240733502587 : Int) * 1099511627776 ≤ (748947054934 : Int) * 12945693024008892763545967204802885573125591897035816436897082526162996133951681346591728282264594844816443097456765334176045460737654784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3506800816188733589572304622843994327812550136376572187996478827310917449788323843023243214042088864695135061829407668756905409482055703866246998349722943488 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P06LogY) * q11EdgeS000G039082P06LogP6) / ((1 : Rat) - (q11EdgeS000G039082P06LogY ^ 2))))) + ((q11EdgeS000G039082P06LogUp - q11EdgeS000G039082P06LogDown) / q11EdgeS000G039082P06LogDown)) + ((q11EdgeS000G039082P06LogK : Rat) * L2.hi))) = N3.frac (748947054934) 1099511627776 := root129_rup_cert (748947054934 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G039082P06LogPositive.lo = N3.frac (187236763733) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G039082P06LogPositive.hi = N3.frac (374473527467) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (748947054932 : Int) * 274877906944 = (187236763733 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P06LogY) * q11EdgeS000G039082P06LogP6) / ((1 : Rat) - (q11EdgeS000G039082P06LogY ^ 2))))) + ((q11EdgeS000G039082P06LogK : Rat) * L2.lo))) = q11EdgeS000G039082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (748947054934 : Int) * 549755813888 = (374473527467 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G039082P06LogY * q11EdgeS000G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P06LogY) * q11EdgeS000G039082P06LogP6) / ((1 : Rat) - (q11EdgeS000G039082P06LogY ^ 2))))) + ((q11EdgeS000G039082P06LogUp - q11EdgeS000G039082P06LogDown) / q11EdgeS000G039082P06LogDown)) + ((q11EdgeS000G039082P06LogK : Rat) * L2.hi))) = q11EdgeS000G039082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G039082P06LogValue : QI := ⟨((187236763733 : Rat) / 274877906944), ((374473527467 : Rat) / 549755813888)⟩
theorem q11EdgeS000G039082P06LogValue_exact : logI q11EdgeS000G039082P06LogArgument = q11EdgeS000G039082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G039082P06LogArgument q11EdgeS000G039082P06LogK q11EdgeS000G039082P06LogPositive q11EdgeS000G039082P06LogValue q11EdgeS000G039082P06LogK_exact q11EdgeS000G039082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P06LogArgument = N3.frac (49495175191952439887196004503614399481507601) (25045941929481746637651382504050840025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25045941929481746637651382504050840025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25045941929481746637651382504050840024999999 rfl
  have hInt7 : (0 : Int) * 25045941929481746637651382504050840025000000 < (49495175191952439887196004503614399481507601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49495175191952439887196004503614399481507600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G039082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082P06LogPositive.lo = N3.frac (187236763733) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G039082P06LogPositive.hi = N3.frac (374473527467) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G039082P06LogValue.lo = N3.frac (187236763733) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G039082P06LogValue.hi = N3.frac (374473527467) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (187236763733 : Int) * 274877906944 = (187236763733 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G039082P06LogPositive.lo = q11EdgeS000G039082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (374473527467 : Int) * 549755813888 = (374473527467 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G039082P06LogPositive.hi = q11EdgeS000G039082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G039082P06AtanMagnitude : Rat := ((7026718184725069533801 : Rat) / 346996749850000000000)
def q11EdgeS000G039082P06AtanReduced : Rat := ((346996749850000000000 : Rat) / 7026718184725069533801)
def q11EdgeS000G039082P06AtanRatio : Rat := ((346996749850000000000 : Rat) / 7026718184725069533801)
def q11EdgeS000G039082P06AtanDown : Rat := ((13574151945 : Rat) / 274877906944)
def q11EdgeS000G039082P06AtanUp : Rat := ((54296607781 : Rat) / 1099511627776)
def q11EdgeS000G039082P06AtanIndex : Nat := 0
theorem q11EdgeS000G039082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G039082P06AtanArgument = q11EdgeS000G039082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G039082P06AtanArgument = N3.frac (7026718184725069533801) (346996749850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (0 : Int) * 346996749850000000000 ≤ (7026718184725069533801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7026718184725069533801 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G039082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G039082P06AtanMagnitude = N3.frac (7026718184725069533801) (346996749850000000000) := rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7026718184725069533801 : Int) * 346996749850000000000 = (7026718184725069533801 : Int) * 346996749850000000000 := rfl
  have hBridge11 : q11EdgeS000G039082P06AtanArgument = q11EdgeS000G039082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G039082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G039082P06AtanMagnitude = q11EdgeS000G039082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G039082P06AtanMagnitude = N3.frac (7026718184725069533801) (346996749850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (1 : Int) * 346996749850000000000 < (7026718184725069533801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6679721434875069533800 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G039082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7026718184725069533801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7026718184725069533801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 346996749850000000000 * (7026718184725069533801 : Int) = (346996749850000000000 : Int) * 1 * (7026718184725069533801 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G039082P06AtanMagnitude) = N3.frac (346996749850000000000) (7026718184725069533801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G039082P06AtanReduced = N3.frac (346996749850000000000) (7026718184725069533801) := rfl
  have hInt14 : (7026718184725069533801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7026718184725069533801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (346996749850000000000 : Int) * 7026718184725069533801 = (346996749850000000000 : Int) * 7026718184725069533801 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G039082P06AtanMagnitude) = q11EdgeS000G039082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G039082P06AtanIndex_exact : atIdx q11EdgeS000G039082P06AtanReduced = q11EdgeS000G039082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G039082P06AtanReduced = N3.frac (346996749850000000000) (7026718184725069533801) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7026718184725069533801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7026718184725069533800 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (346996749850000000000 : Int) * 8 < (1 : Int) * 7026718184725069533801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4250744185925069533800 rfl
  have hBridge13 : q11EdgeS000G039082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G039082P06AtanIndex]
theorem q11EdgeS000G039082P06AtanRatio_exact : (q11EdgeS000G039082P06AtanReduced - (q11EdgeS000G039082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G039082P06AtanReduced * ((q11EdgeS000G039082P06AtanIndex : Rat) / 4)) = q11EdgeS000G039082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G039082P06AtanReduced = N3.frac (346996749850000000000) (7026718184725069533801) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G039082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G039082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G039082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G039082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7026718184725069533801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7026718184725069533801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((346996749850000000000 : Int) * 1 - (0 : Int) * 7026718184725069533801) * (7026718184725069533801 : Int) = (346996749850000000000 : Int) * 7026718184725069533801 * 1 := rfl
  have hBridge16 : (q11EdgeS000G039082P06AtanReduced - ((q11EdgeS000G039082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (346996749850000000000) (7026718184725069533801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7026718184725069533801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (346996749850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7026718184725069533801 * 1 := rfl
  have hBridge22 : (q11EdgeS000G039082P06AtanReduced * ((q11EdgeS000G039082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G039082P06AtanReduced * ((q11EdgeS000G039082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7026718184725069533801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7026718184725069533801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (346996749850000000000 : Int) * 1 * (7026718184725069533801 : Int) = (346996749850000000000 : Int) * 7026718184725069533801 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082P06AtanReduced - ((q11EdgeS000G039082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082P06AtanReduced * ((q11EdgeS000G039082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (346996749850000000000) (7026718184725069533801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G039082P06AtanRatio = N3.frac (346996749850000000000) (7026718184725069533801) := rfl
  have hInt35 : (7026718184725069533801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7026718184725069533801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (346996749850000000000 : Int) * 7026718184725069533801 = (346996749850000000000 : Int) * 7026718184725069533801 := rfl
  have hBridge38 : ((q11EdgeS000G039082P06AtanReduced - ((q11EdgeS000G039082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082P06AtanReduced * ((q11EdgeS000G039082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G039082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G039082P06AtanDown_exact : rdn q11EdgeS000G039082P06AtanRatio = q11EdgeS000G039082P06AtanDown := by
  have hBridge1 : q11EdgeS000G039082P06AtanRatio = N3.frac (346996749850000000000) (7026718184725069533801) := rfl
  have hInt2 : 0 < (7026718184725069533801 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (54296607780 : Int) * 7026718184725069533801 ≤ (346996749850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3944296223579650428220 rfl
  have hInt4 : (346996749850000000000 : Int) * 1099511627776 < ((54296607780 : Int)+1) * 7026718184725069533801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3082421961145419105580 rfl
  have hBridge5 : (rdn q11EdgeS000G039082P06AtanRatio) = N3.frac (54296607780) 1099511627776 := root129_rdn_cert (54296607780 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082P06AtanDown = N3.frac (13574151945) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54296607780 : Int) * 274877906944 = (13574151945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G039082P06AtanRatio) = q11EdgeS000G039082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G039082P06AtanUp_exact : rup q11EdgeS000G039082P06AtanRatio = q11EdgeS000G039082P06AtanUp := by
  have hBridge1 : q11EdgeS000G039082P06AtanRatio = N3.frac (346996749850000000000) (7026718184725069533801) := rfl
  have hInt2 : 0 < (7026718184725069533801 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((54296607781 : Int)-1) * 7026718184725069533801 < (346996749850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944296223579650428219 rfl
  have hInt4 : (346996749850000000000 : Int) * 1099511627776 ≤ (54296607781 : Int) * 7026718184725069533801 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3082421961145419105581 rfl
  have hBridge5 : (rup q11EdgeS000G039082P06AtanRatio) = N3.frac (54296607781) 1099511627776 := root129_rup_cert (54296607781 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082P06AtanUp = N3.frac (54296607781) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54296607781 : Int) * 1099511627776 = (54296607781 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G039082P06AtanRatio) = q11EdgeS000G039082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G039082P06AtanH0 : Rat := ((189468240596535098155213247633752893545986135790404255554267442225046524589264058566296202266722034774270016735245577 : Rat) / (77 * 2 ^ 380))
def q11EdgeS000G039082P06AtanH1 : Rat := ((2505962675455522938501559401503680934637061329924702806259374792386505503787598048166084821077 : Rat) / (231 * 2 ^ 304))
def q11EdgeS000G039082P06AtanH2 : Rat := ((33156907938972178199312189165988931973326290426892014795111872668340237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G039082P06AtanH3 : Rat := ((62680024743487402733965984825723575604017526631 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G039082P06AtanH4 : Rat := ((829478182575824032063271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G039082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082P06AtanP1 : Rat := ((184257601025947283025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G039082P06AtanP2 : Rat := ((33950863535837169245982307546379453150625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G039082P06AtanP3 : Rat := ((6255704667872666997003198137680403051274555135568994830640625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G039082P06AtanP4 : Rat := ((1152661134829037933877789193409477579849475856589667226558818808926019238937890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G039082P06AtanP5 : Rat := ((212386575499444499531644796220143581489032541924378511502887845944474159891438332042207173443369140625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G039082P06AtanP6 : Rat := ((39133840891643874901541110895284591672009659700950986244220046450980036951640716963040778199499182984014503526347900390625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G039082P06AtanH6_exact : hsum (-q11EdgeS000G039082P06AtanDown ^ 2) 6 0 = q11EdgeS000G039082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G039082P06AtanDown = N3.frac (13574151945) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13574151945 : Int) * (13574151945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184257601025947283025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P06AtanDown ^ 2) = (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) := pow_two q11EdgeS000G039082P06AtanDown
  have hBridge8 : (q11EdgeS000G039082P06AtanDown ^ 2) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P06AtanDown ^ 2)) = N3.frac (-184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G039082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G039082P06AtanH5_exact : hsum (-q11EdgeS000G039082P06AtanDown ^ 2) 5 1 = q11EdgeS000G039082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G039082P06AtanDown = N3.frac (13574151945) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13574151945 : Int) * (13574151945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184257601025947283025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P06AtanDown ^ 2) = (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) := pow_two q11EdgeS000G039082P06AtanDown
  have hBridge8 : (q11EdgeS000G039082P06AtanDown ^ 2) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P06AtanDown ^ 2)) = N3.frac (-184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-184257601025947283025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P06AtanDown ^ 2)) * q11EdgeS000G039082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082P06AtanDown ^ 2)) * q11EdgeS000G039082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082P06AtanDown ^ 2)) * q11EdgeS000G039082P06AtanH6)) = q11EdgeS000G039082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P06AtanDown ^ 2) 5 0 q11EdgeS000G039082P06AtanH6 q11EdgeS000G039082P06AtanH5 q11EdgeS000G039082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_578645e5aaf6d7ec : q11EdgeS000G039082P06AtanH4 = N3.frac (829478182575824032063271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G039082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P06AtanH4_exact : hsum (-q11EdgeS000G039082P06AtanDown ^ 2) 4 2 = q11EdgeS000G039082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G039082P06AtanDown = N3.frac (13574151945) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13574151945 : Int) * (13574151945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184257601025947283025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P06AtanDown ^ 2) = (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) := pow_two q11EdgeS000G039082P06AtanDown
  have hBridge8 : (q11EdgeS000G039082P06AtanDown ^ 2) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P06AtanDown ^ 2)) = N3.frac (-184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P06AtanH4 = N3.frac (829478182575824032063271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_578645e5aaf6d7ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-184257601025947283025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-184257601025947283025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P06AtanDown ^ 2)) * q11EdgeS000G039082P06AtanH5) = N3.frac (-184257601025947283025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-184257601025947283025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829478182575824032063271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082P06AtanDown ^ 2)) * q11EdgeS000G039082P06AtanH5)) = N3.frac (829478182575824032063271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829478182575824032063271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829478182575824032063271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082P06AtanDown ^ 2)) * q11EdgeS000G039082P06AtanH5)) = q11EdgeS000G039082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P06AtanDown ^ 2) 4 1 q11EdgeS000G039082P06AtanH5 q11EdgeS000G039082P06AtanH4 q11EdgeS000G039082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f76a0f834703f864 : q11EdgeS000G039082P06AtanH3 = N3.frac (62680024743487402733965984825723575604017526631) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G039082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P06AtanH3_exact : hsum (-q11EdgeS000G039082P06AtanDown ^ 2) 3 3 = q11EdgeS000G039082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G039082P06AtanDown = N3.frac (13574151945) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13574151945 : Int) * (13574151945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184257601025947283025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P06AtanDown ^ 2) = (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) := pow_two q11EdgeS000G039082P06AtanDown
  have hBridge8 : (q11EdgeS000G039082P06AtanDown ^ 2) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P06AtanDown ^ 2)) = N3.frac (-184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P06AtanH3 = N3.frac (62680024743487402733965984825723575604017526631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f76a0f834703f864
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P06AtanH4 = N3.frac (829478182575824032063271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_578645e5aaf6d7ec
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-184257601025947283025 : Int) * (829478182575824032063271 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-16981962224976004656942547150601485260474975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P06AtanDown ^ 2)) * q11EdgeS000G039082P06AtanH4) = N3.frac (-16981962224976004656942547150601485260474975) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-16981962224976004656942547150601485260474975 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62680024743487402733965984825723575604017526631 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082P06AtanDown ^ 2)) * q11EdgeS000G039082P06AtanH4)) = N3.frac (62680024743487402733965984825723575604017526631) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62680024743487402733965984825723575604017526631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62680024743487402733965984825723575604017526631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082P06AtanDown ^ 2)) * q11EdgeS000G039082P06AtanH4)) = q11EdgeS000G039082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P06AtanDown ^ 2) 3 2 q11EdgeS000G039082P06AtanH4 q11EdgeS000G039082P06AtanH3 q11EdgeS000G039082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d207433c948b1909 : q11EdgeS000G039082P06AtanH2 = N3.frac (33156907938972178199312189165988931973326290426892014795111872668340237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G039082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P06AtanH2_exact : hsum (-q11EdgeS000G039082P06AtanDown ^ 2) 2 4 = q11EdgeS000G039082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G039082P06AtanDown = N3.frac (13574151945) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13574151945 : Int) * (13574151945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184257601025947283025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P06AtanDown ^ 2) = (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) := pow_two q11EdgeS000G039082P06AtanDown
  have hBridge8 : (q11EdgeS000G039082P06AtanDown ^ 2) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P06AtanDown ^ 2)) = N3.frac (-184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P06AtanH2 = N3.frac (33156907938972178199312189165988931973326290426892014795111872668340237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d207433c948b1909
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P06AtanH3 = N3.frac (62680024743487402733965984825723575604017526631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f76a0f834703f864
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-184257601025947283025 : Int) * (62680024743487402733965984825723575604017526631 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-11549270991482005543514684243850603318934300335594100321555031738775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P06AtanDown ^ 2)) * q11EdgeS000G039082P06AtanH3) = N3.frac (-11549270991482005543514684243850603318934300335594100321555031738775) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-11549270991482005543514684243850603318934300335594100321555031738775 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33156907938972178199312189165988931973326290426892014795111872668340237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082P06AtanDown ^ 2)) * q11EdgeS000G039082P06AtanH3)) = N3.frac (33156907938972178199312189165988931973326290426892014795111872668340237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33156907938972178199312189165988931973326290426892014795111872668340237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33156907938972178199312189165988931973326290426892014795111872668340237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082P06AtanDown ^ 2)) * q11EdgeS000G039082P06AtanH3)) = q11EdgeS000G039082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P06AtanDown ^ 2) 2 3 q11EdgeS000G039082P06AtanH3 q11EdgeS000G039082P06AtanH2 q11EdgeS000G039082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_af9fff79dba26b82 : q11EdgeS000G039082P06AtanH1 = N3.frac (2505962675455522938501559401503680934637061329924702806259374792386505503787598048166084821077) (((231 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G039082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P06AtanH1_exact : hsum (-q11EdgeS000G039082P06AtanDown ^ 2) 1 5 = q11EdgeS000G039082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G039082P06AtanDown = N3.frac (13574151945) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13574151945 : Int) * (13574151945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184257601025947283025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P06AtanDown ^ 2) = (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) := pow_two q11EdgeS000G039082P06AtanDown
  have hBridge8 : (q11EdgeS000G039082P06AtanDown ^ 2) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P06AtanDown ^ 2)) = N3.frac (-184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P06AtanH1 = N3.frac (2505962675455522938501559401503680934637061329924702806259374792386505503787598048166084821077) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_af9fff79dba26b82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P06AtanH2 = N3.frac (33156907938972178199312189165988931973326290426892014795111872668340237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d207433c948b1909
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-184257601025947283025 : Int) * (33156907938972178199312189165988931973326290426892014795111872668340237 : Int) * (((77 * 2 ^ 304 : Nat) : Int) : Int) = (-1221882462854639927055228872224319926115910357243551508116747072697419173610924617286915385 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P06AtanDown ^ 2)) * q11EdgeS000G039082P06AtanH2) = N3.frac (-1221882462854639927055228872224319926115910357243551508116747072697419173610924617286915385) (((77 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 304 : Nat) : Int) + (-1221882462854639927055228872224319926115910357243551508116747072697419173610924617286915385 : Int) * 3) * (((231 * 2 ^ 304 : Nat) : Int) : Int) = (2505962675455522938501559401503680934637061329924702806259374792386505503787598048166084821077 : Int) * 3 * ((77 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082P06AtanDown ^ 2)) * q11EdgeS000G039082P06AtanH2)) = N3.frac (2505962675455522938501559401503680934637061329924702806259374792386505503787598048166084821077) (((231 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (2505962675455522938501559401503680934637061329924702806259374792386505503787598048166084821077 : Int) * ((231 * 2 ^ 304 : Nat) : Int) = (2505962675455522938501559401503680934637061329924702806259374792386505503787598048166084821077 : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082P06AtanDown ^ 2)) * q11EdgeS000G039082P06AtanH2)) = q11EdgeS000G039082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P06AtanDown ^ 2) 1 4 q11EdgeS000G039082P06AtanH2 q11EdgeS000G039082P06AtanH1 q11EdgeS000G039082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_361bcf0b62402227 : q11EdgeS000G039082P06AtanH0 = N3.frac (189468240596535098155213247633752893545986135790404255554267442225046524589264058566296202266722034774270016735245577) (((77 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G039082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P06AtanH0_exact : hsum (-q11EdgeS000G039082P06AtanDown ^ 2) 0 6 = q11EdgeS000G039082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G039082P06AtanDown = N3.frac (13574151945) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13574151945 : Int) * (13574151945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184257601025947283025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P06AtanDown ^ 2) = (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) := pow_two q11EdgeS000G039082P06AtanDown
  have hBridge8 : (q11EdgeS000G039082P06AtanDown ^ 2) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P06AtanDown ^ 2)) = N3.frac (-184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P06AtanH0 = N3.frac (189468240596535098155213247633752893545986135790404255554267442225046524589264058566296202266722034774270016735245577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_361bcf0b62402227
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P06AtanH1 = N3.frac (2505962675455522938501559401503680934637061329924702806259374792386505503787598048166084821077) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_af9fff79dba26b82
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-184257601025947283025 : Int) * (2505962675455522938501559401503680934637061329924702806259374792386505503787598048166084821077 : Int) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (-153914223613333053879632848188247890960109448710706535233719782886011436066267501134954084911621747111880468105975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P06AtanDown ^ 2)) * q11EdgeS000G039082P06AtanH1) = N3.frac (-153914223613333053879632848188247890960109448710706535233719782886011436066267501134954084911621747111880468105975) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 380 : Nat) : Int) + (-153914223613333053879632848188247890960109448710706535233719782886011436066267501134954084911621747111880468105975 : Int) * 1) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (189468240596535098155213247633752893545986135790404255554267442225046524589264058566296202266722034774270016735245577 : Int) * 1 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082P06AtanDown ^ 2)) * q11EdgeS000G039082P06AtanH1)) = N3.frac (189468240596535098155213247633752893545986135790404255554267442225046524589264058566296202266722034774270016735245577) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (189468240596535098155213247633752893545986135790404255554267442225046524589264058566296202266722034774270016735245577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) = (189468240596535098155213247633752893545986135790404255554267442225046524589264058566296202266722034774270016735245577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082P06AtanDown ^ 2)) * q11EdgeS000G039082P06AtanH1)) = q11EdgeS000G039082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P06AtanDown ^ 2) 0 5 q11EdgeS000G039082P06AtanH1 q11EdgeS000G039082P06AtanH0 q11EdgeS000G039082P06AtanH1_exact hBridge33
theorem q11EdgeS000G039082P06AtanP0_exact : (q11EdgeS000G039082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G039082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G039082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_45bede4251b55583 : q11EdgeS000G039082P06AtanP1 = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G039082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P06AtanP1_exact : (q11EdgeS000G039082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G039082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G039082P06AtanP1 = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_45bede4251b55583
  have hBridge2 : q11EdgeS000G039082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082P06AtanDown = N3.frac (13574151945) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13574151945 : Int) * (13574151945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184257601025947283025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P06AtanDown ^ 2) = (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) := pow_two q11EdgeS000G039082P06AtanDown
  have hBridge10 : (q11EdgeS000G039082P06AtanDown ^ 2) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (184257601025947283025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184257601025947283025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P06AtanP0 * (q11EdgeS000G039082P06AtanDown ^ 2)) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (184257601025947283025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (184257601025947283025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P06AtanP0 * (q11EdgeS000G039082P06AtanDown ^ 2)) = q11EdgeS000G039082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P06AtanDown ^ 2) 0 q11EdgeS000G039082P06AtanP0 q11EdgeS000G039082P06AtanP1 q11EdgeS000G039082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_71107f7bbb47673f : q11EdgeS000G039082P06AtanP2 = N3.frac (33950863535837169245982307546379453150625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G039082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P06AtanP2_exact : (q11EdgeS000G039082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G039082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G039082P06AtanP2 = N3.frac (33950863535837169245982307546379453150625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_71107f7bbb47673f
  have hBridge2 : q11EdgeS000G039082P06AtanP1 = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_45bede4251b55583
  have hBridge3 : q11EdgeS000G039082P06AtanDown = N3.frac (13574151945) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13574151945 : Int) * (13574151945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184257601025947283025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P06AtanDown ^ 2) = (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) := pow_two q11EdgeS000G039082P06AtanDown
  have hBridge10 : (q11EdgeS000G039082P06AtanDown ^ 2) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (184257601025947283025 : Int) * (184257601025947283025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (33950863535837169245982307546379453150625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P06AtanP1 * (q11EdgeS000G039082P06AtanDown ^ 2)) = N3.frac (33950863535837169245982307546379453150625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33950863535837169245982307546379453150625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (33950863535837169245982307546379453150625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P06AtanP1 * (q11EdgeS000G039082P06AtanDown ^ 2)) = q11EdgeS000G039082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P06AtanDown ^ 2) 1 q11EdgeS000G039082P06AtanP1 q11EdgeS000G039082P06AtanP2 q11EdgeS000G039082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_22f55a52d52eaf23 : q11EdgeS000G039082P06AtanP3 = N3.frac (6255704667872666997003198137680403051274555135568994830640625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G039082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P06AtanP3_exact : (q11EdgeS000G039082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G039082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G039082P06AtanP3 = N3.frac (6255704667872666997003198137680403051274555135568994830640625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_22f55a52d52eaf23
  have hBridge2 : q11EdgeS000G039082P06AtanP2 = N3.frac (33950863535837169245982307546379453150625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_71107f7bbb47673f
  have hBridge3 : q11EdgeS000G039082P06AtanDown = N3.frac (13574151945) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13574151945 : Int) * (13574151945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184257601025947283025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P06AtanDown ^ 2) = (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) := pow_two q11EdgeS000G039082P06AtanDown
  have hBridge10 : (q11EdgeS000G039082P06AtanDown ^ 2) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33950863535837169245982307546379453150625 : Int) * (184257601025947283025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (6255704667872666997003198137680403051274555135568994830640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P06AtanP2 * (q11EdgeS000G039082P06AtanDown ^ 2)) = N3.frac (6255704667872666997003198137680403051274555135568994830640625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6255704667872666997003198137680403051274555135568994830640625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (6255704667872666997003198137680403051274555135568994830640625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P06AtanP2 * (q11EdgeS000G039082P06AtanDown ^ 2)) = q11EdgeS000G039082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P06AtanDown ^ 2) 2 q11EdgeS000G039082P06AtanP2 q11EdgeS000G039082P06AtanP3 q11EdgeS000G039082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_897c3add1fd950dc : q11EdgeS000G039082P06AtanP4 = N3.frac (1152661134829037933877789193409477579849475856589667226558818808926019238937890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G039082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P06AtanP4_exact : (q11EdgeS000G039082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G039082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G039082P06AtanP4 = N3.frac (1152661134829037933877789193409477579849475856589667226558818808926019238937890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_897c3add1fd950dc
  have hBridge2 : q11EdgeS000G039082P06AtanP3 = N3.frac (6255704667872666997003198137680403051274555135568994830640625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_22f55a52d52eaf23
  have hBridge3 : q11EdgeS000G039082P06AtanDown = N3.frac (13574151945) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13574151945 : Int) * (13574151945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184257601025947283025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P06AtanDown ^ 2) = (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) := pow_two q11EdgeS000G039082P06AtanDown
  have hBridge10 : (q11EdgeS000G039082P06AtanDown ^ 2) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6255704667872666997003198137680403051274555135568994830640625 : Int) * (184257601025947283025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1152661134829037933877789193409477579849475856589667226558818808926019238937890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P06AtanP3 * (q11EdgeS000G039082P06AtanDown ^ 2)) = N3.frac (1152661134829037933877789193409477579849475856589667226558818808926019238937890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1152661134829037933877789193409477579849475856589667226558818808926019238937890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1152661134829037933877789193409477579849475856589667226558818808926019238937890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P06AtanP3 * (q11EdgeS000G039082P06AtanDown ^ 2)) = q11EdgeS000G039082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P06AtanDown ^ 2) 3 q11EdgeS000G039082P06AtanP3 q11EdgeS000G039082P06AtanP4 q11EdgeS000G039082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9adb82bed0227c0e : q11EdgeS000G039082P06AtanP5 = N3.frac (212386575499444499531644796220143581489032541924378511502887845944474159891438332042207173443369140625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G039082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P06AtanP5_exact : (q11EdgeS000G039082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G039082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G039082P06AtanP5 = N3.frac (212386575499444499531644796220143581489032541924378511502887845944474159891438332042207173443369140625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9adb82bed0227c0e
  have hBridge2 : q11EdgeS000G039082P06AtanP4 = N3.frac (1152661134829037933877789193409477579849475856589667226558818808926019238937890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_897c3add1fd950dc
  have hBridge3 : q11EdgeS000G039082P06AtanDown = N3.frac (13574151945) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13574151945 : Int) * (13574151945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184257601025947283025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P06AtanDown ^ 2) = (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) := pow_two q11EdgeS000G039082P06AtanDown
  have hBridge10 : (q11EdgeS000G039082P06AtanDown ^ 2) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1152661134829037933877789193409477579849475856589667226558818808926019238937890625 : Int) * (184257601025947283025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (212386575499444499531644796220143581489032541924378511502887845944474159891438332042207173443369140625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P06AtanP4 * (q11EdgeS000G039082P06AtanDown ^ 2)) = N3.frac (212386575499444499531644796220143581489032541924378511502887845944474159891438332042207173443369140625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (212386575499444499531644796220143581489032541924378511502887845944474159891438332042207173443369140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (212386575499444499531644796220143581489032541924378511502887845944474159891438332042207173443369140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P06AtanP4 * (q11EdgeS000G039082P06AtanDown ^ 2)) = q11EdgeS000G039082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P06AtanDown ^ 2) 4 q11EdgeS000G039082P06AtanP4 q11EdgeS000G039082P06AtanP5 q11EdgeS000G039082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3acf79308a6f6f61 : q11EdgeS000G039082P06AtanP6 = N3.frac (39133840891643874901541110895284591672009659700950986244220046450980036951640716963040778199499182984014503526347900390625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G039082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P06AtanP6_exact : (q11EdgeS000G039082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G039082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G039082P06AtanP6 = N3.frac (39133840891643874901541110895284591672009659700950986244220046450980036951640716963040778199499182984014503526347900390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3acf79308a6f6f61
  have hBridge2 : q11EdgeS000G039082P06AtanP5 = N3.frac (212386575499444499531644796220143581489032541924378511502887845944474159891438332042207173443369140625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9adb82bed0227c0e
  have hBridge3 : q11EdgeS000G039082P06AtanDown = N3.frac (13574151945) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13574151945 : Int) * (13574151945 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (184257601025947283025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P06AtanDown ^ 2) = (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanDown) := pow_two q11EdgeS000G039082P06AtanDown
  have hBridge10 : (q11EdgeS000G039082P06AtanDown ^ 2) = N3.frac (184257601025947283025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (212386575499444499531644796220143581489032541924378511502887845944474159891438332042207173443369140625 : Int) * (184257601025947283025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (39133840891643874901541110895284591672009659700950986244220046450980036951640716963040778199499182984014503526347900390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P06AtanP5 * (q11EdgeS000G039082P06AtanDown ^ 2)) = N3.frac (39133840891643874901541110895284591672009659700950986244220046450980036951640716963040778199499182984014503526347900390625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39133840891643874901541110895284591672009659700950986244220046450980036951640716963040778199499182984014503526347900390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (39133840891643874901541110895284591672009659700950986244220046450980036951640716963040778199499182984014503526347900390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P06AtanP5 * (q11EdgeS000G039082P06AtanDown ^ 2)) = q11EdgeS000G039082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P06AtanDown ^ 2) 5 q11EdgeS000G039082P06AtanP5 q11EdgeS000G039082P06AtanP6 q11EdgeS000G039082P06AtanP5_exact hBridge19
def q11EdgeS000G039082P06AtanSeries : QI := ⟨((2526225713173376378534694624903120302443480389295857750780193601169266980183570863463115737330984544844206088945403261673826785926108097590512931516395 : Rat) / (1001 * 2 ^ 494)), ((2526225713219940656374108562752020949154024421114646262374937485804740402907638774063208886356952850495521404710484592027202672708487526755813442244629 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS000G039082P06AtanShifted : QI := ⟨((2526225713173376378534694624903120302443480389295857750780193601169266980183570863463115737330984544844206088945403261673826785926108097590512931516395 : Rat) / (1001 * 2 ^ 494)), ((2526225713219940656374108562752020949154024421114646262374937485804740402907638774063208886356952850495521404710484592027202672708487526755813442244629 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS000G039082P06AtanPositive : QI := ⟨((7428665946938314047435000658628946020726718432589010541413823873056587880898615282667478517833380212566576620420228617690137639880076940755522748037232886467869056507 : Rat) / (95462799072265625 * 2 ^ 494)), ((7428665946942754763043159086127956928509169991401009800556264284590175810990390073514373364971110584084823370985185812389717481684776125682837811894697576068682310149 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G039082P06AtanValue : QI := ⟨((836428145179 : Rat) / 549755813888), ((209107036295 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_644cf3e1027d27d8 : q11EdgeS000G039082P06AtanSeries.lo = N3.frac (2526225713173376378534694624903120302443480389295857750780193601169266980183570863463115737330984544844206088945403261673826785926108097590512931516395) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G039082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f77941540801da1 : q11EdgeS000G039082P06AtanSeries.hi = N3.frac (2526225713219940656374108562752020949154024421114646262374937485804740402907638774063208886356952850495521404710484592027202672708487526755813442244629) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G039082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P06AtanSeries_exact : atser q11EdgeS000G039082P06AtanRatio = q11EdgeS000G039082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G039082P06AtanRatio q11EdgeS000G039082P06AtanDown q11EdgeS000G039082P06AtanUp q11EdgeS000G039082P06AtanH0 q11EdgeS000G039082P06AtanP6 q11EdgeS000G039082P06AtanSeries
    q11EdgeS000G039082P06AtanDown_exact q11EdgeS000G039082P06AtanUp_exact q11EdgeS000G039082P06AtanH0_exact q11EdgeS000G039082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P06AtanDown = N3.frac (13574151945) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G039082P06AtanUp = N3.frac (54296607781) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G039082P06AtanH0 = N3.frac (189468240596535098155213247633752893545986135790404255554267442225046524589264058566296202266722034774270016735245577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_361bcf0b62402227
  have hBridge7 : q11EdgeS000G039082P06AtanP6 = N3.frac (39133840891643874901541110895284591672009659700950986244220046450980036951640716963040778199499182984014503526347900390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3acf79308a6f6f61
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (13574151945 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13574151945 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G039082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (13574151945 : Int) * (189468240596535098155213247633752893545986135790404255554267442225046524589264058566296202266722034774270016735245577 : Int) * (((77 * 2 ^ 418 : Nat) : Int) : Int) = (2571870686609184862884353817257473487576625652082350037868236453929290409468849046706283505444938317105514983621916299087197265 : Int) * 274877906944 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanH0) = N3.frac (2571870686609184862884353817257473487576625652082350037868236453929290409468849046706283505444938317105514983621916299087197265) (((77 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13574151945 : Int) * (39133840891643874901541110895284591672009659700950986244220046450980036951640716963040778199499182984014503526347900390625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (531208702454628238742090953956688031373140724288451948276647788540561015743285709105054472511045432728371376950384710834068603515625 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanP6) = N3.frac (531208702454628238742090953956688031373140724288451948276647788540561015743285709105054472511045432728371376950384710834068603515625) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (531208702454628238742090953956688031373140724288451948276647788540561015743285709105054472511045432728371376950384710834068603515625 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (531208702454628238742090953956688031373140724288451948276647788540561015743285709105054472511045432728371376950384710834068603515625 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanP6) / (13 : Rat)) = N3.frac (531208702454628238742090953956688031373140724288451948276647788540561015743285709105054472511045432728371376950384710834068603515625) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((2571870686609184862884353817257473487576625652082350037868236453929290409468849046706283505444938317105514983621916299087197265 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (531208702454628238742090953956688031373140724288451948276647788540561015743285709105054472511045432728371376950384710834068603515625 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (2526225713173376378534694624903120302443480389295857750780193601169266980183570863463115737330984544844206088945403261673826785926108097590512931516395 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanH0) - ((q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanP6) / (13 : Rat))) = N3.frac (2526225713173376378534694624903120302443480389295857750780193601169266980183570863463115737330984544844206088945403261673826785926108097590512931516395) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((2571870686609184862884353817257473487576625652082350037868236453929290409468849046706283505444938317105514983621916299087197265 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (531208702454628238742090953956688031373140724288451948276647788540561015743285709105054472511045432728371376950384710834068603515625 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (2526225713173376460340834802915869068725487298625814582243865141590867014787330298709512161796983747022594855646399901843018836285353566037077872922645 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanH0) + ((q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanP6) / (13 : Rat))) = N3.frac (2526225713173376460340834802915869068725487298625814582243865141590867014787330298709512161796983747022594855646399901843018836285353566037077872922645) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((54296607781 : Int) * 274877906944 - (13574151945 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G039082P06AtanUp - q11EdgeS000G039082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((2526225713173376460340834802915869068725487298625814582243865141590867014787330298709512161796983747022594855646399901843018836285353566037077872922645 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 494 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (2526225713219940656374108562752020949154024421114646262374937485804740402907638774063208886356952850495521404710484592027202672708487526755813442244629 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanH0) + ((q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G039082P06AtanUp - q11EdgeS000G039082P06AtanDown)) = N3.frac (2526225713219940656374108562752020949154024421114646262374937485804740402907638774063208886356952850495521404710484592027202672708487526755813442244629) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G039082P06AtanSeries.lo = N3.frac (2526225713173376378534694624903120302443480389295857750780193601169266980183570863463115737330984544844206088945403261673826785926108097590512931516395) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_644cf3e1027d27d8
  have hBridge52 : q11EdgeS000G039082P06AtanSeries.hi = N3.frac (2526225713219940656374108562752020949154024421114646262374937485804740402907638774063208886356952850495521404710484592027202672708487526755813442244629) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0f77941540801da1
  have hInt53 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (2526225713173376378534694624903120302443480389295857750780193601169266980183570863463115737330984544844206088945403261673826785926108097590512931516395 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (2526225713173376378534694624903120302443480389295857750780193601169266980183570863463115737330984544844206088945403261673826785926108097590512931516395 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanH0) - ((q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanP6) / (13 : Rat))) = q11EdgeS000G039082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (2526225713219940656374108562752020949154024421114646262374937485804740402907638774063208886356952850495521404710484592027202672708487526755813442244629 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (2526225713219940656374108562752020949154024421114646262374937485804740402907638774063208886356952850495521404710484592027202672708487526755813442244629 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanH0) + ((q11EdgeS000G039082P06AtanDown * q11EdgeS000G039082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G039082P06AtanUp - q11EdgeS000G039082P06AtanDown)) = q11EdgeS000G039082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c3823aae9b4ff9a3 : q11EdgeS000G039082P06AtanShifted.lo = N3.frac (2526225713173376378534694624903120302443480389295857750780193601169266980183570863463115737330984544844206088945403261673826785926108097590512931516395) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G039082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_739cc5970352c33c : q11EdgeS000G039082P06AtanShifted.hi = N3.frac (2526225713219940656374108562752020949154024421114646262374937485804740402907638774063208886356952850495521404710484592027202672708487526755813442244629) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G039082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P06AtanShifted_exact : atanS q11EdgeS000G039082P06AtanReduced = q11EdgeS000G039082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G039082P06AtanReduced q11EdgeS000G039082P06AtanRatio q11EdgeS000G039082P06AtanIndex q11EdgeS000G039082P06AtanSeries q11EdgeS000G039082P06AtanShifted
    q11EdgeS000G039082P06AtanIndex_exact q11EdgeS000G039082P06AtanRatio_exact q11EdgeS000G039082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P06AtanSeries.lo = N3.frac (2526225713173376378534694624903120302443480389295857750780193601169266980183570863463115737330984544844206088945403261673826785926108097590512931516395) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_644cf3e1027d27d8
  have hBridge5 : q11EdgeS000G039082P06AtanSeries.hi = N3.frac (2526225713219940656374108562752020949154024421114646262374937485804740402907638774063208886356952850495521404710484592027202672708487526755813442244629) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0f77941540801da1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (2526225713173376378534694624903120302443480389295857750780193601169266980183570863463115737330984544844206088945403261673826785926108097590512931516395 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (2526225713173376378534694624903120302443480389295857750780193601169266980183570863463115737330984544844206088945403261673826785926108097590512931516395 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G039082P06AtanSeries.lo) = N3.frac (2526225713173376378534694624903120302443480389295857750780193601169266980183570863463115737330984544844206088945403261673826785926108097590512931516395) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (2526225713219940656374108562752020949154024421114646262374937485804740402907638774063208886356952850495521404710484592027202672708487526755813442244629 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (2526225713219940656374108562752020949154024421114646262374937485804740402907638774063208886356952850495521404710484592027202672708487526755813442244629 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G039082P06AtanSeries.hi) = N3.frac (2526225713219940656374108562752020949154024421114646262374937485804740402907638774063208886356952850495521404710484592027202672708487526755813442244629) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G039082P06AtanShifted.lo = N3.frac (2526225713173376378534694624903120302443480389295857750780193601169266980183570863463115737330984544844206088945403261673826785926108097590512931516395) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c3823aae9b4ff9a3
  have hBridge17 : q11EdgeS000G039082P06AtanShifted.hi = N3.frac (2526225713219940656374108562752020949154024421114646262374937485804740402907638774063208886356952850495521404710484592027202672708487526755813442244629) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_739cc5970352c33c
  have hInt18 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (2526225713173376378534694624903120302443480389295857750780193601169266980183570863463115737330984544844206088945403261673826785926108097590512931516395 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (2526225713173376378534694624903120302443480389295857750780193601169266980183570863463115737330984544844206088945403261673826785926108097590512931516395 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G039082P06AtanSeries.lo) = q11EdgeS000G039082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (2526225713219940656374108562752020949154024421114646262374937485804740402907638774063208886356952850495521404710484592027202672708487526755813442244629 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (2526225713219940656374108562752020949154024421114646262374937485804740402907638774063208886356952850495521404710484592027202672708487526755813442244629 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G039082P06AtanSeries.hi) = q11EdgeS000G039082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G039082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_396aade1afa1da8a : q11EdgeS000G039082P06AtanPositive.lo = N3.frac (7428665946938314047435000658628946020726718432589010541413823873056587880898615282667478517833380212566576620420228617690137639880076940755522748037232886467869056507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G039082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_96e7501b84331e1c : q11EdgeS000G039082P06AtanPositive.hi = N3.frac (7428665946942754763043159086127956928509169991401009800556264284590175810990390073514373364971110584084823370985185812389717481684776125682837811894697576068682310149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G039082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P06AtanPositive_exact : atanP q11EdgeS000G039082P06AtanMagnitude = q11EdgeS000G039082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G039082P06AtanMagnitude q11EdgeS000G039082P06AtanReduced q11EdgeS000G039082P06AtanShifted q11EdgeS000G039082P06AtanPositive
    q11EdgeS000G039082P06AtanReduced_exact q11EdgeS000G039082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P06AtanMagnitude = N3.frac (7026718184725069533801) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (1 : Int) * 346996749850000000000 < (7026718184725069533801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6679721434875069533800 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G039082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G039082P06AtanShifted.lo = N3.frac (2526225713173376378534694624903120302443480389295857750780193601169266980183570863463115737330984544844206088945403261673826785926108097590512931516395) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c3823aae9b4ff9a3
  have hBridge24 : q11EdgeS000G039082P06AtanShifted.hi = N3.frac (2526225713219940656374108562752020949154024421114646262374937485804740402907638774063208886356952850495521404710484592027202672708487526755813442244629) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_739cc5970352c33c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (2526225713219940656374108562752020949154024421114646262374937485804740402907638774063208886356952850495521404710484592027202672708487526755813442244629 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7428665946938314047435000658628946020726718432589010541413823873056587880898615282667478517833380212566576620420228617690137639880076940755522748037232886467869056507 : Int) * 100000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082P06AtanShifted.hi) = N3.frac (7428665946938314047435000658628946020726718432589010541413823873056587880898615282667478517833380212566576620420228617690137639880076940755522748037232886467869056507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (2526225713173376378534694624903120302443480389295857750780193601169266980183570863463115737330984544844206088945403261673826785926108097590512931516395 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7428665946942754763043159086127956928509169991401009800556264284590175810990390073514373364971110584084823370985185812389717481684776125682837811894697576068682310149 : Int) * 200000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082P06AtanShifted.lo) = N3.frac (7428665946942754763043159086127956928509169991401009800556264284590175810990390073514373364971110584084823370985185812389717481684776125682837811894697576068682310149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G039082P06AtanPositive.lo = N3.frac (7428665946938314047435000658628946020726718432589010541413823873056587880898615282667478517833380212566576620420228617690137639880076940755522748037232886467869056507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_396aade1afa1da8a
  have hBridge46 : q11EdgeS000G039082P06AtanPositive.hi = N3.frac (7428665946942754763043159086127956928509169991401009800556264284590175810990390073514373364971110584084823370985185812389717481684776125682837811894697576068682310149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_96e7501b84331e1c
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7428665946938314047435000658628946020726718432589010541413823873056587880898615282667478517833380212566576620420228617690137639880076940755522748037232886467869056507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7428665946938314047435000658628946020726718432589010541413823873056587880898615282667478517833380212566576620420228617690137639880076940755522748037232886467869056507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082P06AtanShifted.hi) = q11EdgeS000G039082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7428665946942754763043159086127956928509169991401009800556264284590175810990390073514373364971110584084823370985185812389717481684776125682837811894697576068682310149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7428665946942754763043159086127956928509169991401009800556264284590175810990390073514373364971110584084823370985185812389717481684776125682837811894697576068682310149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082P06AtanShifted.lo) = q11EdgeS000G039082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G039082P06AtanValue_exact : atanI q11EdgeS000G039082P06AtanArgument = q11EdgeS000G039082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G039082P06AtanArgument q11EdgeS000G039082P06AtanMagnitude q11EdgeS000G039082P06AtanPositive q11EdgeS000G039082P06AtanValue
    q11EdgeS000G039082P06AtanMagnitude_exact q11EdgeS000G039082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P06AtanArgument = N3.frac (7026718184725069533801) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (0 : Int) * 346996749850000000000 ≤ (7026718184725069533801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7026718184725069533801 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G039082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082P06AtanPositive.lo = N3.frac (7428665946938314047435000658628946020726718432589010541413823873056587880898615282667478517833380212566576620420228617690137639880076940755522748037232886467869056507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_396aade1afa1da8a
  have hBridge10 : q11EdgeS000G039082P06AtanPositive.hi = N3.frac (7428665946942754763043159086127956928509169991401009800556264284590175810990390073514373364971110584084823370985185812389717481684776125682837811894697576068682310149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_96e7501b84331e1c
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1672856290358 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7428665946938314047435000658628946020726718432589010541413823873056587880898615282667478517833380212566576620420228617690137639880076940755522748037232886467869056507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4493703094099919731578684460139739838719587735391804420874751726005998292106236431337630682758757071675254900992404967101789160323333627956230787885709442032894738432 rfl
  have hInt13 : (7428665946938314047435000658628946020726718432589010541413823873056587880898615282667478517833380212566576620420228617690137639880076940755522748037232886467869056507 : Int) * 1099511627776 < ((1672856290358 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 388906747878686867816594957083634336365329047120127019765898456158059693141553233881785581563985839466911908464670079020622439137553205780638690514290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G039082P06AtanPositive.lo) = N3.frac (1672856290358) 1099511627776 := root129_rdn_cert (1672856290358 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1672856290360 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7428665946942754763043159086127956928509169991401009800556264284590175810990390073514373364971110584084823370985185812389717481684776125682837811894697576068682310149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4493711698937875537313368888779105580884573133490579710612691056675733659729745737630829672656727359831820859432921086940751866315076901345747820918469607343075098623 rfl
  have hInt17 : (7428665946942754763043159086127956928509169991401009800556264284590175810990390073514373364971110584084823370985185812389717481684776125682837811894697576068682310149 : Int) * 1099511627776 ≤ (1672856290360 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 388898143040731062081910528444268594200343649021351730027959125488324325518043927588586591666015551310345950024153959181659733145809932391121657481530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G039082P06AtanPositive.hi) = N3.frac (1672856290360) 1099511627776 := root129_rup_cert (1672856290360 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G039082P06AtanValue.lo = N3.frac (836428145179) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G039082P06AtanValue.hi = N3.frac (209107036295) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1672856290358 : Int) * 549755813888 = (836428145179 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G039082P06AtanPositive.lo) = q11EdgeS000G039082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1672856290360 : Int) * 137438953472 = (209107036295 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G039082P06AtanPositive.hi) = q11EdgeS000G039082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G039082P06 : EV := ⟨⟨((-451002062943 : Rat) / 549755813888), ((-225501031471 : Rat) / 274877906944)⟩, ⟨((187236763733 : Rat) / 549755813888), ((374473527467 : Rat) / 1099511627776)⟩, ⟨((836428145179 : Rat) / 549755813888), ((209107036295 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G039082P06AtU_exact : edge q11EdgeS000G039082P06U q11EdgeS000G039082Y = q11EdgeS000G039082P06 := by
  refine q11Edge082_exact q11EdgeS000G039082P06U q11EdgeS000G039082Y q11EdgeS000G039082P06LogArgument q11EdgeS000G039082P06AtanArgument q11EdgeS000G039082P06LogValue q11EdgeS000G039082P06AtanValue q11EdgeS000G039082P06
    q11EdgeS000G039082P06LogArgument_exact q11EdgeS000G039082P06AtanArgument_exact q11EdgeS000G039082P06LogValue_exact q11EdgeS000G039082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P06U = N3.frac (7026718184725069533801) (5004592084224422245000) := rfl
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
  have hInt18 : (0 : Int) * 5004592084224422245000 ≤ (7026718184725069533801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7026718184725069533801 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G039082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000918416844884449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000918416844884448 rfl
  have hInt22 : (0 : Int) * 1000918416844884449 ≤ (69399349970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69399349970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G039082P06LogValue.lo = N3.frac (187236763733) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G039082P06LogValue.hi = N3.frac (374473527467) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (187236763733 : Int) * (549755813888 : Int) = (187236763733 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P06LogValue.lo) = N3.frac (187236763733) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (374473527467 : Int) * (1099511627776 : Int) = (374473527467 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P06LogValue.hi) = N3.frac (374473527467) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G039082P06AtanValue.lo = N3.frac (836428145179) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G039082P06AtanValue.hi = N3.frac (209107036295) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((187236763733 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-362519050155 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P06LogValue.lo) - (1 : Rat)) = N3.frac (-362519050155) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (550260718888047899309309427712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7026718184725069533801 : Int) * (-362519050155 : Int) * (550260718888047899309309427712000 : Int) = (-509463840406679607441973437357831 : Int) * 5004592084224422245000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P06LogValue.lo) - (1 : Rat))) = N3.frac (-509463840406679607441973437357831) (550260718888047899309309427712000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4298911866312874213353979904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (69399349970000000 : Int) * (836428145179 : Int) * (4298911866312874213353979904 : Int) = (453496637281526478864296875 : Int) * 1000918416844884449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G039082Y * q11EdgeS000G039082P06AtanValue.lo) = N3.frac (453496637281526478864296875) (4298911866312874213353979904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (550260718888047899309309427712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4298911866312874213353979904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (550260718888047899309309427712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-509463840406679607441973437357831 : Int) * 4298911866312874213353979904 + (453496637281526478864296875 : Int) * 550260718888047899309309427712000) * (550260718888047899309309427712000 : Int) = (-451416270834644218147343437357831 : Int) * 550260718888047899309309427712000 * 4298911866312874213353979904 := rfl
  have hBridge57 : ((q11EdgeS000G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P06AtanValue.lo)) = N3.frac (-451416270834644218147343437357831) (550260718888047899309309427712000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((374473527467 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-725038100309 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P06LogValue.hi) - (1 : Rat)) = N3.frac (-725038100309) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5502607188880478993093094277120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7026718184725069533801 : Int) * (-725038100309 : Int) * (5502607188880478993093094277120000 : Int) = (-5094638404059769356235009304044509 : Int) * 5004592084224422245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P06LogValue.hi) - (1 : Rat))) = N3.frac (-5094638404059769356235009304044509) (5502607188880478993093094277120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074727966578218553338494976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (69399349970000000 : Int) * (209107036295 : Int) * (1074727966578218553338494976 : Int) = (113374159320517165321484375 : Int) * 1000918416844884449 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G039082Y * q11EdgeS000G039082P06AtanValue.hi) = N3.frac (113374159320517165321484375) (1074727966578218553338494976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5502607188880478993093094277120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074727966578218553338494976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5502607188880478993093094277120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5094638404059769356235009304044509 : Int) * 1074727966578218553338494976 + (113374159320517165321484375 : Int) * 5502607188880478993093094277120000) * (5502607188880478993093094277120000 : Int) = (-4514162708338721469789009304044509 : Int) * 5502607188880478993093094277120000 * 1074727966578218553338494976 := rfl
  have hBridge77 : ((q11EdgeS000G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P06AtanValue.hi)) = N3.frac (-4514162708338721469789009304044509) (5502607188880478993093094277120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (550260718888047899309309427712000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-902004125886 : Int) * 550260718888047899309309427712000 ≤ (-451416270834644218147343437357831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44276880379771666241613562118144 rfl
  have hInt80 : (-451416270834644218147343437357831 : Int) * 1099511627776 < ((-902004125886 : Int)+1) * 550260718888047899309309427712000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 505983838508276233067695865593855 rfl
  have hBridge81 : (rdn ((q11EdgeS000G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P06AtanValue.lo))) = N3.frac (-902004125886) 1099511627776 := root129_rdn_cert (-902004125886 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5502607188880478993093094277120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-902004125884 : Int)-1) * 5502607188880478993093094277120000 < (-4514162708338721469789009304044509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3429173886648628699134564306518015 rfl
  have hInt84 : (-4514162708338721469789009304044509 : Int) * 1099511627776 ≤ (-902004125884 : Int) * 5502607188880478993093094277120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2073433302231850293958529970601984 rfl
  have hBridge85 : (rup ((q11EdgeS000G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P06AtanValue.hi))) = N3.frac (-902004125884) 1099511627776 := root129_rup_cert (-902004125884 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G039082P06.g.lo = N3.frac (-451002062943) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-902004125886 : Int) * 549755813888 = (-451002062943 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P06AtanValue.lo))) = q11EdgeS000G039082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G039082P06.g.hi = N3.frac (-225501031471) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-902004125884 : Int) * 274877906944 = (-225501031471 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P06AtanValue.hi))) = q11EdgeS000G039082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G039082P06.l.lo = N3.frac (187236763733) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (187236763733 : Int) * 549755813888 = (187236763733 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P06LogValue.lo) = q11EdgeS000G039082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G039082P06.l.hi = N3.frac (374473527467) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (374473527467 : Int) * 1099511627776 = (374473527467 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P06LogValue.hi) = q11EdgeS000G039082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G039082P06.a.lo = N3.frac (836428145179) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (836428145179 : Int) * 549755813888 = (836428145179 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G039082P06AtanValue.lo = q11EdgeS000G039082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G039082P06.a.hi = N3.frac (209107036295) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (209107036295 : Int) * 137438953472 = (209107036295 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G039082P06AtanValue.hi = q11EdgeS000G039082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G039082P06_exact : edge (q11EdgeS000G039082X - pinnedEdge 6) q11EdgeS000G039082Y = q11EdgeS000G039082P06 := by
  rw [q11EdgeS000G039082P06U_exact]
  exact q11EdgeS000G039082P06AtU_exact

end Li2Lean.P0.Q11Data
end
