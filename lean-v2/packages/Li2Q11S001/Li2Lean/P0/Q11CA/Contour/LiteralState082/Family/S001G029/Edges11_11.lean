/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G029.Coordinates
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
def q11EdgeS001G029082F02U : Rat := ((61413620666788724989 : Rat) / 12535586291083805000)
def q11EdgeS001G029082F02LogArgument : Rat := ((3773965529267626470631354132456273050121 : Rat) / 157140923661208226299241533278025000000)
def q11EdgeS001G029082F02AtanArgument : Rat := ((61413620666788724989 : Rat) / 1527326377500000000)
theorem q11EdgeS001G029082F02U_exact : q11EdgeS001G029082X + frequencyEdge 2 = q11EdgeS001G029082F02U := by
  have hBridge1 : q11EdgeS001G029082X = N3.frac (30074654939079212489) (12535586291083805000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30074654939079212489 : Int) * 2 + (5 : Int) * 12535586291083805000) * (12535586291083805000 : Int) = (61413620666788724989 : Int) * 12535586291083805000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G029082X + frequencyEdge 2) = N3.frac (61413620666788724989) (12535586291083805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G029082F02U = N3.frac (61413620666788724989) (12535586291083805000) := rfl
  have hInt9 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (61413620666788724989 : Int) * 12535586291083805000 = (61413620666788724989 : Int) * 12535586291083805000 := rfl
  have hBridge12 : (q11EdgeS001G029082X + frequencyEdge 2) = q11EdgeS001G029082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G029082F02LogArgument_exact : q11EdgeS001G029082F02U ^ 2 + q11EdgeS001G029082Y ^ 2 = q11EdgeS001G029082F02LogArgument := by
  have hBridge1 : q11EdgeS001G029082F02U = N3.frac (61413620666788724989) (12535586291083805000) := rfl
  have hInt2 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61413620666788724989 : Int) * (61413620666788724989 : Int) * (157140923661208226299241533278025000000 : Int) = (3771632803404219198125104132456273050121 : Int) * 12535586291083805000 * 12535586291083805000 := rfl
  have hBridge6 : (q11EdgeS001G029082F02U * q11EdgeS001G029082F02U) = N3.frac (3771632803404219198125104132456273050121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F02U ^ 2) = (q11EdgeS001G029082F02U * q11EdgeS001G029082F02U) := pow_two q11EdgeS001G029082F02U
  have hBridge8 : (q11EdgeS001G029082F02U ^ 2) = N3.frac (3771632803404219198125104132456273050121) (157140923661208226299241533278025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt10 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6285636946448329051969661331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (305465275500000 : Int) * (305465275500000 : Int) * (6285636946448329051969661331121 : Int) = (93309034536290900250000000000 : Int) * 2507117258216761 * 2507117258216761 := rfl
  have hBridge14 : (q11EdgeS001G029082Y * q11EdgeS001G029082Y) = N3.frac (93309034536290900250000000000) (6285636946448329051969661331121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G029082Y ^ 2) = (q11EdgeS001G029082Y * q11EdgeS001G029082Y) := pow_two q11EdgeS001G029082Y
  have hBridge16 : (q11EdgeS001G029082Y ^ 2) = N3.frac (93309034536290900250000000000) (6285636946448329051969661331121) := hBridge15.trans hBridge14
  have hInt17 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6285636946448329051969661331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3771632803404219198125104132456273050121 : Int) * 6285636946448329051969661331121 + (93309034536290900250000000000 : Int) * 157140923661208226299241533278025000000) * (157140923661208226299241533278025000000 : Int) = (3773965529267626470631354132456273050121 : Int) * 157140923661208226299241533278025000000 * 6285636946448329051969661331121 := rfl
  have hBridge21 : ((q11EdgeS001G029082F02U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = N3.frac (3773965529267626470631354132456273050121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G029082F02LogArgument = N3.frac (3773965529267626470631354132456273050121) (157140923661208226299241533278025000000) := rfl
  have hInt23 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3773965529267626470631354132456273050121 : Int) * 157140923661208226299241533278025000000 = (3773965529267626470631354132456273050121 : Int) * 157140923661208226299241533278025000000 := rfl
  have hBridge26 : ((q11EdgeS001G029082F02U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = q11EdgeS001G029082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G029082F02AtanArgument_exact : q11EdgeS001G029082F02U / q11EdgeS001G029082Y = q11EdgeS001G029082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G029082F02U = N3.frac (61413620666788724989) (12535586291083805000) := rfl
  have hBridge2 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305465275500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61413620666788724989 : Int) * 2507117258216761 * (1527326377500000000 : Int) = (61413620666788724989 : Int) * 12535586291083805000 * (305465275500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G029082F02U / q11EdgeS001G029082Y) = N3.frac (61413620666788724989) (1527326377500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G029082F02AtanArgument = N3.frac (61413620666788724989) (1527326377500000000) := rfl
  have hInt10 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (61413620666788724989 : Int) * 1527326377500000000 = (61413620666788724989 : Int) * 1527326377500000000 := rfl
  have hBridge13 : (q11EdgeS001G029082F02U / q11EdgeS001G029082Y) = q11EdgeS001G029082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G029082F02LogK : Int := 5
def q11EdgeS001G029082F02LogDown : Rat := ((825198587193 : Rat) / 1099511627776)
def q11EdgeS001G029082F02LogUp : Rat := ((412599293597 : Rat) / 549755813888)
def q11EdgeS001G029082F02LogY : Rat := ((-274313040583 : Rat) / 1924710214969)
theorem q11EdgeS001G029082F02LogK_exact : logRed q11EdgeS001G029082F02LogArgument = q11EdgeS001G029082F02LogK := by
  have hBridge1 : q11EdgeS001G029082F02LogArgument = N3.frac (3773965529267626470631354132456273050121) (157140923661208226299241533278025000000) := rfl
  have hInt2 : (157140923661208226299241533278025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-42422142874434432685844872954349603719 : Int) * 3773965529267626470631354132456273050121 + (1018828839462294636374096122458760751111 : Int) * 157140923661208226299241533278025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G029082F02LogArgument.num = (3773965529267626470631354132456273050121 : Int) ∧ q11EdgeS001G029082F02LogArgument.den = (157140923661208226299241533278025000000 : Nat) := N3.canonical hInt2 (-42422142874434432685844872954349603719) (1018828839462294636374096122458760751111) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3773965529267626470631354132456273050121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3773965529267626470631354132456273050121 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3773965529267626470631354132456273050121 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 157140923661208226299241533278025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (157140923661208226299241533278025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 157140923661208226299241533278025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5028509557158663241575729064896800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3773965529267626470631354132456273050121 : Int) * 1 * (5028509557158663241575729064896800000000 : Int) = (3773965529267626470631354132456273050121 : Int) * 157140923661208226299241533278025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G029082F02LogArgument / pow2z (5 : Int)) = N3.frac (3773965529267626470631354132456273050121) (5028509557158663241575729064896800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (5028509557158663241575729064896800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5028509557158663241575729064896799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3773965529267626470631354132456273050121 : Int) * 3 ≤ (4 : Int) * 5028509557158663241575729064896800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8792141640831773554408853862218380849637 rfl
  have hBridge42 : (q11EdgeS001G029082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (5028509557158663241575729064896800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5028509557158663241575729064896799999999 rfl
  have hInt45 : (2 : Int) * 5028509557158663241575729064896800000000 ≤ (3773965529267626470631354132456273050121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1264877473485552928742604267575219150363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G029082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 126 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G029082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G029082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3773965529267626470631354132456273050121 : Int) - (Nat.log2 157140923661208226299241533278025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G029082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G029082F02LogDown_exact : rdn (q11EdgeS001G029082F02LogArgument / pow2z q11EdgeS001G029082F02LogK) = q11EdgeS001G029082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G029082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G029082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F02LogArgument = N3.frac (3773965529267626470631354132456273050121) (157140923661208226299241533278025000000) := rfl
  have hInt10 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5028509557158663241575729064896800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3773965529267626470631354132456273050121 : Int) * 1 * (5028509557158663241575729064896800000000 : Int) = (3773965529267626470631354132456273050121 : Int) * 157140923661208226299241533278025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F02LogArgument / pow2z q11EdgeS001G029082F02LogK) = N3.frac (3773965529267626470631354132456273050121) (5028509557158663241575729064896800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5028509557158663241575729064896800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (825198587193 : Int) * 5028509557158663241575729064896800000000 ≤ (3773965529267626470631354132456273050121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1734363575072757128314724134178743760896 rfl
  have hInt18 : (3773965529267626470631354132456273050121 : Int) * 1099511627776 < ((825198587193 : Int)+1) * 5028509557158663241575729064896800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3294145982085906113261004930718056239103 rfl
  have hBridge19 : (rdn (q11EdgeS001G029082F02LogArgument / pow2z q11EdgeS001G029082F02LogK)) = N3.frac (825198587193) 1099511627776 := root129_rdn_cert (825198587193 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082F02LogDown = N3.frac (825198587193) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825198587193 : Int) * 1099511627776 = (825198587193 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G029082F02LogArgument / pow2z q11EdgeS001G029082F02LogK)) = q11EdgeS001G029082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082F02LogUp_exact : rup (q11EdgeS001G029082F02LogArgument / pow2z q11EdgeS001G029082F02LogK) = q11EdgeS001G029082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G029082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G029082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F02LogArgument = N3.frac (3773965529267626470631354132456273050121) (157140923661208226299241533278025000000) := rfl
  have hInt10 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5028509557158663241575729064896800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3773965529267626470631354132456273050121 : Int) * 1 * (5028509557158663241575729064896800000000 : Int) = (3773965529267626470631354132456273050121 : Int) * 157140923661208226299241533278025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F02LogArgument / pow2z q11EdgeS001G029082F02LogK) = N3.frac (3773965529267626470631354132456273050121) (5028509557158663241575729064896800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5028509557158663241575729064896800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((825198587194 : Int)-1) * 5028509557158663241575729064896800000000 < (3773965529267626470631354132456273050121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734363575072757128314724134178743760895 rfl
  have hInt18 : (3773965529267626470631354132456273050121 : Int) * 1099511627776 ≤ (825198587194 : Int) * 5028509557158663241575729064896800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3294145982085906113261004930718056239104 rfl
  have hBridge19 : (rup (q11EdgeS001G029082F02LogArgument / pow2z q11EdgeS001G029082F02LogK)) = N3.frac (825198587194) 1099511627776 := root129_rup_cert (825198587194 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082F02LogUp = N3.frac (412599293597) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825198587194 : Int) * 549755813888 = (412599293597 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G029082F02LogArgument / pow2z q11EdgeS001G029082F02LogK)) = q11EdgeS001G029082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082F02LogY_exact : logCoordinate q11EdgeS001G029082F02LogDown = q11EdgeS001G029082F02LogY := by
  have hBridge1 : q11EdgeS001G029082F02LogDown = N3.frac (825198587193) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((825198587193 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-274313040583 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G029082F02LogDown - (1 : Rat)) = N3.frac (-274313040583) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((825198587193 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1924710214969 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G029082F02LogDown + (1 : Rat)) = N3.frac (1924710214969) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-274313040583 : Int) * 1099511627776 * (1924710214969 : Int) = (-274313040583 : Int) * 1099511627776 * (1924710214969 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G029082F02LogDown - (1 : Rat)) / (q11EdgeS001G029082F02LogDown + (1 : Rat))) = N3.frac (-274313040583) (1924710214969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G029082F02LogDown = ((q11EdgeS001G029082F02LogDown - (1 : Rat)) / (q11EdgeS001G029082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G029082F02LogDown = N3.frac (-274313040583) (1924710214969) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G029082F02LogY = N3.frac (-274313040583) (1924710214969) := rfl
  have hInt23 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-274313040583 : Int) * 1924710214969 = (-274313040583 : Int) * 1924710214969 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G029082F02LogDown = q11EdgeS001G029082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G029082F02LogH0 : Rat := ((2434016335568288657576865287429786572332835908177918670648746254594299534972868946238763499589289967209798379453211190262291628 : Rat) / 2417445830737079552483015881532107663718370531033900391397166445984159288860174056980263903218689608735462483691328682231225465)
def q11EdgeS001G029082F02LogH1 : Rat := ((220212938224396337885959898895680529309866044227305094406003975026689121521157864035705997302631122467 : Rat) / 652568413826500556477584280302926183221273792272196423734095406115059017066021897076880536105006933065)
def q11EdgeS001G029082F02LogH2 : Rat := ((35750403124928876775649519528568861058917874690057970490383603635837031751008 : Rat) / 176155150741969065331661432059984832291614803119290366861189819779853077904665)
def q11EdgeS001G029082F02LogH3 : Rat := ((1380436508871182886034807278005410426257866419541135 : Rat) / 9510309256609533469382567584071843327869046429820053)
def q11EdgeS001G029082F02LogH4 : Rat := ((41426832325771171553199572 : Rat) / 366746431748995404975425139)
def q11EdgeS001G029082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082F02LogP1 : Rat := ((75247644233890604979889 : Rat) / 3704509411606014191670961)
def q11EdgeS001G029082F02LogP2 : Rat := ((5662207962750170011647444360890477086094452321 : Rat) / 13723389980677537473856518880334550256665290663521)
def q11EdgeS001G029082F02LogP3 : Rat := ((426067810359327299905504810316303281932862969488981879823898674372369 : Rat) / 50838427342559614814332303624815247414607446787673987550126932115397713681)
def q11EdgeS001G029082F02LogP4 : Rat := ((32060599013431430670170339440747248341806513363381484428362215667899985771148954452942287041 : Rat) / 188331432561760622360053183348607845085504701954457842347502281707087739412993332489720212440117441)
def q11EdgeS001G029082F02LogP5 : Rat := ((2412484548488112412748768860299084679847786704706476868556752956126113105279296227855499856079520327100027470318449 : Rat) / 697675564426285585132183515593681865430987166243549896507118743429771800536846769691273853742767563848618321411638869330801)
def q11EdgeS001G029082F02LogP6 : Rat := ((181533779024391691617019391409246090522763134310041344177728724025417847490121194915764564659391768741836399286351304235248926816070672161 : Rat) / 2584545694664713059120192444887726546381043512566235041652605393079917825822006332813607233653743903136952354504301342294836681602545706802054569761)
theorem q11EdgeS001G029082F02LogH6_exact : hsum (q11EdgeS001G029082F02LogY ^ 2) 6 0 = q11EdgeS001G029082F02LogH6 := by
  have hBridge1 : q11EdgeS001G029082F02LogY = N3.frac (-274313040583) (1924710214969) := rfl
  have hInt2 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274313040583 : Int) * (-274313040583 : Int) * (3704509411606014191670961 : Int) = (75247644233890604979889 : Int) * 1924710214969 * 1924710214969 := rfl
  have hBridge6 : (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) = N3.frac (75247644233890604979889) (3704509411606014191670961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F02LogY ^ 2) = (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) := pow_two q11EdgeS001G029082F02LogY
  have hBridge8 : (q11EdgeS001G029082F02LogY ^ 2) = N3.frac (75247644233890604979889) (3704509411606014191670961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G029082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G029082F02LogH5_exact : hsum (q11EdgeS001G029082F02LogY ^ 2) 5 1 = q11EdgeS001G029082F02LogH5 := by
  have hBridge1 : q11EdgeS001G029082F02LogY = N3.frac (-274313040583) (1924710214969) := rfl
  have hInt2 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274313040583 : Int) * (-274313040583 : Int) * (3704509411606014191670961 : Int) = (75247644233890604979889 : Int) * 1924710214969 * 1924710214969 := rfl
  have hBridge6 : (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) = N3.frac (75247644233890604979889) (3704509411606014191670961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F02LogY ^ 2) = (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) := pow_two q11EdgeS001G029082F02LogY
  have hBridge8 : (q11EdgeS001G029082F02LogY ^ 2) = N3.frac (75247644233890604979889) (3704509411606014191670961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75247644233890604979889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3704509411606014191670961 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G029082F02LogY ^ 2) * q11EdgeS001G029082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082F02LogY ^ 2) * q11EdgeS001G029082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082F02LogY ^ 2) * q11EdgeS001G029082F02LogH6)) = q11EdgeS001G029082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F02LogY ^ 2) 5 0 q11EdgeS001G029082F02LogH6 q11EdgeS001G029082F02LogH5 q11EdgeS001G029082F02LogH6_exact hBridge32
theorem q11EdgeS001G029082F02LogH4_exact : hsum (q11EdgeS001G029082F02LogY ^ 2) 4 2 = q11EdgeS001G029082F02LogH4 := by
  have hBridge1 : q11EdgeS001G029082F02LogY = N3.frac (-274313040583) (1924710214969) := rfl
  have hInt2 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274313040583 : Int) * (-274313040583 : Int) * (3704509411606014191670961 : Int) = (75247644233890604979889 : Int) * 1924710214969 * 1924710214969 := rfl
  have hBridge6 : (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) = N3.frac (75247644233890604979889) (3704509411606014191670961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F02LogY ^ 2) = (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) := pow_two q11EdgeS001G029082F02LogY
  have hBridge8 : (q11EdgeS001G029082F02LogY ^ 2) = N3.frac (75247644233890604979889) (3704509411606014191670961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F02LogH4 = N3.frac (41426832325771171553199572) (366746431748995404975425139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40749603527666156108380571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75247644233890604979889 : Int) * (1 : Int) * (40749603527666156108380571 : Int) = (75247644233890604979889 : Int) * 3704509411606014191670961 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G029082F02LogY ^ 2) * q11EdgeS001G029082F02LogH5) = N3.frac (75247644233890604979889) (40749603527666156108380571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40749603527666156108380571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (366746431748995404975425139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40749603527666156108380571 + (75247644233890604979889 : Int) * 9) * (366746431748995404975425139 : Int) = (41426832325771171553199572 : Int) * 9 * 40749603527666156108380571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082F02LogY ^ 2) * q11EdgeS001G029082F02LogH5)) = N3.frac (41426832325771171553199572) (366746431748995404975425139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (366746431748995404975425139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366746431748995404975425139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41426832325771171553199572 : Int) * 366746431748995404975425139 = (41426832325771171553199572 : Int) * 366746431748995404975425139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082F02LogY ^ 2) * q11EdgeS001G029082F02LogH5)) = q11EdgeS001G029082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F02LogY ^ 2) 4 1 q11EdgeS001G029082F02LogH5 q11EdgeS001G029082F02LogH4 q11EdgeS001G029082F02LogH5_exact hBridge32
theorem q11EdgeS001G029082F02LogH3_exact : hsum (q11EdgeS001G029082F02LogY ^ 2) 3 3 = q11EdgeS001G029082F02LogH3 := by
  have hBridge1 : q11EdgeS001G029082F02LogY = N3.frac (-274313040583) (1924710214969) := rfl
  have hInt2 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274313040583 : Int) * (-274313040583 : Int) * (3704509411606014191670961 : Int) = (75247644233890604979889 : Int) * 1924710214969 * 1924710214969 := rfl
  have hBridge6 : (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) = N3.frac (75247644233890604979889) (3704509411606014191670961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F02LogY ^ 2) = (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) := pow_two q11EdgeS001G029082F02LogY
  have hBridge8 : (q11EdgeS001G029082F02LogY ^ 2) = N3.frac (75247644233890604979889) (3704509411606014191670961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F02LogH3 = N3.frac (1380436508871182886034807278005410426257866419541135) (9510309256609533469382567584071843327869046429820053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F02LogH4 = N3.frac (41426832325771171553199572) (366746431748995404975425139) := rfl
  have hInt19 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366746431748995404975425139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1358615608087076209911795369153120475409863775688579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75247644233890604979889 : Int) * (41426832325771171553199572 : Int) * (1358615608087076209911795369153120475409863775688579 : Int) = (3117271540586668017573129836041421549714663407508 : Int) * 3704509411606014191670961 * 366746431748995404975425139 := rfl
  have hBridge23 : ((q11EdgeS001G029082F02LogY ^ 2) * q11EdgeS001G029082F02LogH4) = N3.frac (3117271540586668017573129836041421549714663407508) (1358615608087076209911795369153120475409863775688579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1358615608087076209911795369153120475409863775688579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9510309256609533469382567584071843327869046429820053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1358615608087076209911795369153120475409863775688579 + (3117271540586668017573129836041421549714663407508 : Int) * 7) * (9510309256609533469382567584071843327869046429820053 : Int) = (1380436508871182886034807278005410426257866419541135 : Int) * 7 * 1358615608087076209911795369153120475409863775688579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082F02LogY ^ 2) * q11EdgeS001G029082F02LogH4)) = N3.frac (1380436508871182886034807278005410426257866419541135) (9510309256609533469382567584071843327869046429820053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9510309256609533469382567584071843327869046429820053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9510309256609533469382567584071843327869046429820053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1380436508871182886034807278005410426257866419541135 : Int) * 9510309256609533469382567584071843327869046429820053 = (1380436508871182886034807278005410426257866419541135 : Int) * 9510309256609533469382567584071843327869046429820053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082F02LogY ^ 2) * q11EdgeS001G029082F02LogH4)) = q11EdgeS001G029082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F02LogY ^ 2) 3 2 q11EdgeS001G029082F02LogH4 q11EdgeS001G029082F02LogH3 q11EdgeS001G029082F02LogH4_exact hBridge32
theorem q11EdgeS001G029082F02LogH2_exact : hsum (q11EdgeS001G029082F02LogY ^ 2) 2 4 = q11EdgeS001G029082F02LogH2 := by
  have hBridge1 : q11EdgeS001G029082F02LogY = N3.frac (-274313040583) (1924710214969) := rfl
  have hInt2 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274313040583 : Int) * (-274313040583 : Int) * (3704509411606014191670961 : Int) = (75247644233890604979889 : Int) * 1924710214969 * 1924710214969 := rfl
  have hBridge6 : (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) = N3.frac (75247644233890604979889) (3704509411606014191670961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F02LogY ^ 2) = (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) := pow_two q11EdgeS001G029082F02LogY
  have hBridge8 : (q11EdgeS001G029082F02LogY ^ 2) = N3.frac (75247644233890604979889) (3704509411606014191670961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F02LogH2 = N3.frac (35750403124928876775649519528568861058917874690057970490383603635837031751008) (176155150741969065331661432059984832291614803119290366861189819779853077904665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F02LogH3 = N3.frac (1380436508871182886034807278005410426257866419541135) (9510309256609533469382567584071843327869046429820053) := rfl
  have hInt19 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9510309256609533469382567584071843327869046429820053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35231030148393813066332286411996966458322960623858073372237963955970615580933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75247644233890604979889 : Int) * (1380436508871182886034807278005410426257866419541135 : Int) * (35231030148393813066332286411996966458322960623858073372237963955970615580933 : Int) = (103874595307012741863446623314378920118982813239979423629127935973283234015 : Int) * 3704509411606014191670961 * 9510309256609533469382567584071843327869046429820053 := rfl
  have hBridge23 : ((q11EdgeS001G029082F02LogY ^ 2) * q11EdgeS001G029082F02LogH3) = N3.frac (103874595307012741863446623314378920118982813239979423629127935973283234015) (35231030148393813066332286411996966458322960623858073372237963955970615580933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35231030148393813066332286411996966458322960623858073372237963955970615580933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (176155150741969065331661432059984832291614803119290366861189819779853077904665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35231030148393813066332286411996966458322960623858073372237963955970615580933 + (103874595307012741863446623314378920118982813239979423629127935973283234015 : Int) * 5) * (176155150741969065331661432059984832291614803119290366861189819779853077904665 : Int) = (35750403124928876775649519528568861058917874690057970490383603635837031751008 : Int) * 5 * 35231030148393813066332286411996966458322960623858073372237963955970615580933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082F02LogY ^ 2) * q11EdgeS001G029082F02LogH3)) = N3.frac (35750403124928876775649519528568861058917874690057970490383603635837031751008) (176155150741969065331661432059984832291614803119290366861189819779853077904665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (176155150741969065331661432059984832291614803119290366861189819779853077904665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (176155150741969065331661432059984832291614803119290366861189819779853077904665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35750403124928876775649519528568861058917874690057970490383603635837031751008 : Int) * 176155150741969065331661432059984832291614803119290366861189819779853077904665 = (35750403124928876775649519528568861058917874690057970490383603635837031751008 : Int) * 176155150741969065331661432059984832291614803119290366861189819779853077904665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082F02LogY ^ 2) * q11EdgeS001G029082F02LogH3)) = q11EdgeS001G029082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F02LogY ^ 2) 2 3 q11EdgeS001G029082F02LogH3 q11EdgeS001G029082F02LogH2 q11EdgeS001G029082F02LogH3_exact hBridge32
theorem q11EdgeS001G029082F02LogH1_exact : hsum (q11EdgeS001G029082F02LogY ^ 2) 1 5 = q11EdgeS001G029082F02LogH1 := by
  have hBridge1 : q11EdgeS001G029082F02LogY = N3.frac (-274313040583) (1924710214969) := rfl
  have hInt2 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274313040583 : Int) * (-274313040583 : Int) * (3704509411606014191670961 : Int) = (75247644233890604979889 : Int) * 1924710214969 * 1924710214969 := rfl
  have hBridge6 : (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) = N3.frac (75247644233890604979889) (3704509411606014191670961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F02LogY ^ 2) = (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) := pow_two q11EdgeS001G029082F02LogY
  have hBridge8 : (q11EdgeS001G029082F02LogY ^ 2) = N3.frac (75247644233890604979889) (3704509411606014191670961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F02LogH1 = N3.frac (220212938224396337885959898895680529309866044227305094406003975026689121521157864035705997302631122467) (652568413826500556477584280302926183221273792272196423734095406115059017066021897076880536105006933065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F02LogH2 = N3.frac (35750403124928876775649519528568861058917874690057970490383603635837031751008) (176155150741969065331661432059984832291614803119290366861189819779853077904665) := rfl
  have hInt19 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176155150741969065331661432059984832291614803119290366861189819779853077904665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (652568413826500556477584280302926183221273792272196423734095406115059017066021897076880536105006933065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75247644233890604979889 : Int) * (35750403124928876775649519528568861058917874690057970490383603635837031751008 : Int) * (652568413826500556477584280302926183221273792272196423734095406115059017066021897076880536105006933065 : Int) = (2690133615562819060098472128038468236108113469906286494638839655002782499150565010079151934295478112 : Int) * 3704509411606014191670961 * 176155150741969065331661432059984832291614803119290366861189819779853077904665 := rfl
  have hBridge23 : ((q11EdgeS001G029082F02LogY ^ 2) * q11EdgeS001G029082F02LogH2) = N3.frac (2690133615562819060098472128038468236108113469906286494638839655002782499150565010079151934295478112) (652568413826500556477584280302926183221273792272196423734095406115059017066021897076880536105006933065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (652568413826500556477584280302926183221273792272196423734095406115059017066021897076880536105006933065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (652568413826500556477584280302926183221273792272196423734095406115059017066021897076880536105006933065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 652568413826500556477584280302926183221273792272196423734095406115059017066021897076880536105006933065 + (2690133615562819060098472128038468236108113469906286494638839655002782499150565010079151934295478112 : Int) * 3) * (652568413826500556477584280302926183221273792272196423734095406115059017066021897076880536105006933065 : Int) = (220212938224396337885959898895680529309866044227305094406003975026689121521157864035705997302631122467 : Int) * 3 * 652568413826500556477584280302926183221273792272196423734095406115059017066021897076880536105006933065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082F02LogY ^ 2) * q11EdgeS001G029082F02LogH2)) = N3.frac (220212938224396337885959898895680529309866044227305094406003975026689121521157864035705997302631122467) (652568413826500556477584280302926183221273792272196423734095406115059017066021897076880536105006933065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (652568413826500556477584280302926183221273792272196423734095406115059017066021897076880536105006933065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (652568413826500556477584280302926183221273792272196423734095406115059017066021897076880536105006933065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (220212938224396337885959898895680529309866044227305094406003975026689121521157864035705997302631122467 : Int) * 652568413826500556477584280302926183221273792272196423734095406115059017066021897076880536105006933065 = (220212938224396337885959898895680529309866044227305094406003975026689121521157864035705997302631122467 : Int) * 652568413826500556477584280302926183221273792272196423734095406115059017066021897076880536105006933065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082F02LogY ^ 2) * q11EdgeS001G029082F02LogH2)) = q11EdgeS001G029082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F02LogY ^ 2) 1 4 q11EdgeS001G029082F02LogH2 q11EdgeS001G029082F02LogH1 q11EdgeS001G029082F02LogH2_exact hBridge32
theorem q11EdgeS001G029082F02LogH0_exact : hsum (q11EdgeS001G029082F02LogY ^ 2) 0 6 = q11EdgeS001G029082F02LogH0 := by
  have hBridge1 : q11EdgeS001G029082F02LogY = N3.frac (-274313040583) (1924710214969) := rfl
  have hInt2 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274313040583 : Int) * (-274313040583 : Int) * (3704509411606014191670961 : Int) = (75247644233890604979889 : Int) * 1924710214969 * 1924710214969 := rfl
  have hBridge6 : (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) = N3.frac (75247644233890604979889) (3704509411606014191670961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F02LogY ^ 2) = (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) := pow_two q11EdgeS001G029082F02LogY
  have hBridge8 : (q11EdgeS001G029082F02LogY ^ 2) = N3.frac (75247644233890604979889) (3704509411606014191670961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F02LogH0 = N3.frac (2434016335568288657576865287429786572332835908177918670648746254594299534972868946238763499589289967209798379453211190262291628) (2417445830737079552483015881532107663718370531033900391397166445984159288860174056980263903218689608735462483691328682231225465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F02LogH1 = N3.frac (220212938224396337885959898895680529309866044227305094406003975026689121521157864035705997302631122467) (652568413826500556477584280302926183221273792272196423734095406115059017066021897076880536105006933065) := rfl
  have hInt19 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (652568413826500556477584280302926183221273792272196423734095406115059017066021897076880536105006933065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2417445830737079552483015881532107663718370531033900391397166445984159288860174056980263903218689608735462483691328682231225465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75247644233890604979889 : Int) * (220212938224396337885959898895680529309866044227305094406003975026689121521157864035705997302631122467 : Int) * (2417445830737079552483015881532107663718370531033900391397166445984159288860174056980263903218689608735462483691328682231225465 : Int) = (16570504831209105093849405897678908614465377144018279251579808610140246112694889258499596370600358474335895761882508031066163 : Int) * 3704509411606014191670961 * 652568413826500556477584280302926183221273792272196423734095406115059017066021897076880536105006933065 := rfl
  have hBridge23 : ((q11EdgeS001G029082F02LogY ^ 2) * q11EdgeS001G029082F02LogH1) = N3.frac (16570504831209105093849405897678908614465377144018279251579808610140246112694889258499596370600358474335895761882508031066163) (2417445830737079552483015881532107663718370531033900391397166445984159288860174056980263903218689608735462483691328682231225465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2417445830737079552483015881532107663718370531033900391397166445984159288860174056980263903218689608735462483691328682231225465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2417445830737079552483015881532107663718370531033900391397166445984159288860174056980263903218689608735462483691328682231225465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2417445830737079552483015881532107663718370531033900391397166445984159288860174056980263903218689608735462483691328682231225465 + (16570504831209105093849405897678908614465377144018279251579808610140246112694889258499596370600358474335895761882508031066163 : Int) * 1) * (2417445830737079552483015881532107663718370531033900391397166445984159288860174056980263903218689608735462483691328682231225465 : Int) = (2434016335568288657576865287429786572332835908177918670648746254594299534972868946238763499589289967209798379453211190262291628 : Int) * 1 * 2417445830737079552483015881532107663718370531033900391397166445984159288860174056980263903218689608735462483691328682231225465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082F02LogY ^ 2) * q11EdgeS001G029082F02LogH1)) = N3.frac (2434016335568288657576865287429786572332835908177918670648746254594299534972868946238763499589289967209798379453211190262291628) (2417445830737079552483015881532107663718370531033900391397166445984159288860174056980263903218689608735462483691328682231225465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2417445830737079552483015881532107663718370531033900391397166445984159288860174056980263903218689608735462483691328682231225465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2417445830737079552483015881532107663718370531033900391397166445984159288860174056980263903218689608735462483691328682231225465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2434016335568288657576865287429786572332835908177918670648746254594299534972868946238763499589289967209798379453211190262291628 : Int) * 2417445830737079552483015881532107663718370531033900391397166445984159288860174056980263903218689608735462483691328682231225465 = (2434016335568288657576865287429786572332835908177918670648746254594299534972868946238763499589289967209798379453211190262291628 : Int) * 2417445830737079552483015881532107663718370531033900391397166445984159288860174056980263903218689608735462483691328682231225465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082F02LogY ^ 2) * q11EdgeS001G029082F02LogH1)) = q11EdgeS001G029082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F02LogY ^ 2) 0 5 q11EdgeS001G029082F02LogH1 q11EdgeS001G029082F02LogH0 q11EdgeS001G029082F02LogH1_exact hBridge32
theorem q11EdgeS001G029082F02LogP0_exact : (q11EdgeS001G029082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G029082F02LogP0 := by
  have hBridge1 : q11EdgeS001G029082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G029082F02LogP1_exact : (q11EdgeS001G029082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G029082F02LogP1 := by
  have hBridge1 : q11EdgeS001G029082F02LogP1 = N3.frac (75247644233890604979889) (3704509411606014191670961) := rfl
  have hBridge2 : q11EdgeS001G029082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082F02LogY = N3.frac (-274313040583) (1924710214969) := rfl
  have hInt4 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274313040583 : Int) * (-274313040583 : Int) * (3704509411606014191670961 : Int) = (75247644233890604979889 : Int) * 1924710214969 * 1924710214969 := rfl
  have hBridge8 : (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) = N3.frac (75247644233890604979889) (3704509411606014191670961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F02LogY ^ 2) = (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) := pow_two q11EdgeS001G029082F02LogY
  have hBridge10 : (q11EdgeS001G029082F02LogY ^ 2) = N3.frac (75247644233890604979889) (3704509411606014191670961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (75247644233890604979889 : Int) * (3704509411606014191670961 : Int) = (75247644233890604979889 : Int) * 1 * 3704509411606014191670961 := rfl
  have hBridge15 : (q11EdgeS001G029082F02LogP0 * (q11EdgeS001G029082F02LogY ^ 2)) = N3.frac (75247644233890604979889) (3704509411606014191670961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75247644233890604979889 : Int) * 3704509411606014191670961 = (75247644233890604979889 : Int) * 3704509411606014191670961 := rfl
  have hBridge19 : (q11EdgeS001G029082F02LogP0 * (q11EdgeS001G029082F02LogY ^ 2)) = q11EdgeS001G029082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F02LogY ^ 2) 0 q11EdgeS001G029082F02LogP0 q11EdgeS001G029082F02LogP1 q11EdgeS001G029082F02LogP0_exact hBridge19
theorem q11EdgeS001G029082F02LogP2_exact : (q11EdgeS001G029082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G029082F02LogP2 := by
  have hBridge1 : q11EdgeS001G029082F02LogP2 = N3.frac (5662207962750170011647444360890477086094452321) (13723389980677537473856518880334550256665290663521) := rfl
  have hBridge2 : q11EdgeS001G029082F02LogP1 = N3.frac (75247644233890604979889) (3704509411606014191670961) := rfl
  have hBridge3 : q11EdgeS001G029082F02LogY = N3.frac (-274313040583) (1924710214969) := rfl
  have hInt4 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274313040583 : Int) * (-274313040583 : Int) * (3704509411606014191670961 : Int) = (75247644233890604979889 : Int) * 1924710214969 * 1924710214969 := rfl
  have hBridge8 : (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) = N3.frac (75247644233890604979889) (3704509411606014191670961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F02LogY ^ 2) = (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) := pow_two q11EdgeS001G029082F02LogY
  have hBridge10 : (q11EdgeS001G029082F02LogY ^ 2) = N3.frac (75247644233890604979889) (3704509411606014191670961) := hBridge9.trans hBridge8
  have hInt11 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13723389980677537473856518880334550256665290663521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75247644233890604979889 : Int) * (75247644233890604979889 : Int) * (13723389980677537473856518880334550256665290663521 : Int) = (5662207962750170011647444360890477086094452321 : Int) * 3704509411606014191670961 * 3704509411606014191670961 := rfl
  have hBridge15 : (q11EdgeS001G029082F02LogP1 * (q11EdgeS001G029082F02LogY ^ 2)) = N3.frac (5662207962750170011647444360890477086094452321) (13723389980677537473856518880334550256665290663521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13723389980677537473856518880334550256665290663521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13723389980677537473856518880334550256665290663521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5662207962750170011647444360890477086094452321 : Int) * 13723389980677537473856518880334550256665290663521 = (5662207962750170011647444360890477086094452321 : Int) * 13723389980677537473856518880334550256665290663521 := rfl
  have hBridge19 : (q11EdgeS001G029082F02LogP1 * (q11EdgeS001G029082F02LogY ^ 2)) = q11EdgeS001G029082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F02LogY ^ 2) 1 q11EdgeS001G029082F02LogP1 q11EdgeS001G029082F02LogP2 q11EdgeS001G029082F02LogP1_exact hBridge19
theorem q11EdgeS001G029082F02LogP3_exact : (q11EdgeS001G029082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G029082F02LogP3 := by
  have hBridge1 : q11EdgeS001G029082F02LogP3 = N3.frac (426067810359327299905504810316303281932862969488981879823898674372369) (50838427342559614814332303624815247414607446787673987550126932115397713681) := rfl
  have hBridge2 : q11EdgeS001G029082F02LogP2 = N3.frac (5662207962750170011647444360890477086094452321) (13723389980677537473856518880334550256665290663521) := rfl
  have hBridge3 : q11EdgeS001G029082F02LogY = N3.frac (-274313040583) (1924710214969) := rfl
  have hInt4 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274313040583 : Int) * (-274313040583 : Int) * (3704509411606014191670961 : Int) = (75247644233890604979889 : Int) * 1924710214969 * 1924710214969 := rfl
  have hBridge8 : (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) = N3.frac (75247644233890604979889) (3704509411606014191670961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F02LogY ^ 2) = (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) := pow_two q11EdgeS001G029082F02LogY
  have hBridge10 : (q11EdgeS001G029082F02LogY ^ 2) = N3.frac (75247644233890604979889) (3704509411606014191670961) := hBridge9.trans hBridge8
  have hInt11 : (13723389980677537473856518880334550256665290663521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50838427342559614814332303624815247414607446787673987550126932115397713681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5662207962750170011647444360890477086094452321 : Int) * (75247644233890604979889 : Int) * (50838427342559614814332303624815247414607446787673987550126932115397713681 : Int) = (426067810359327299905504810316303281932862969488981879823898674372369 : Int) * 13723389980677537473856518880334550256665290663521 * 3704509411606014191670961 := rfl
  have hBridge15 : (q11EdgeS001G029082F02LogP2 * (q11EdgeS001G029082F02LogY ^ 2)) = N3.frac (426067810359327299905504810316303281932862969488981879823898674372369) (50838427342559614814332303624815247414607446787673987550126932115397713681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50838427342559614814332303624815247414607446787673987550126932115397713681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50838427342559614814332303624815247414607446787673987550126932115397713681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (426067810359327299905504810316303281932862969488981879823898674372369 : Int) * 50838427342559614814332303624815247414607446787673987550126932115397713681 = (426067810359327299905504810316303281932862969488981879823898674372369 : Int) * 50838427342559614814332303624815247414607446787673987550126932115397713681 := rfl
  have hBridge19 : (q11EdgeS001G029082F02LogP2 * (q11EdgeS001G029082F02LogY ^ 2)) = q11EdgeS001G029082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F02LogY ^ 2) 2 q11EdgeS001G029082F02LogP2 q11EdgeS001G029082F02LogP3 q11EdgeS001G029082F02LogP2_exact hBridge19
theorem q11EdgeS001G029082F02LogP4_exact : (q11EdgeS001G029082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G029082F02LogP4 := by
  have hBridge1 : q11EdgeS001G029082F02LogP4 = N3.frac (32060599013431430670170339440747248341806513363381484428362215667899985771148954452942287041) (188331432561760622360053183348607845085504701954457842347502281707087739412993332489720212440117441) := rfl
  have hBridge2 : q11EdgeS001G029082F02LogP3 = N3.frac (426067810359327299905504810316303281932862969488981879823898674372369) (50838427342559614814332303624815247414607446787673987550126932115397713681) := rfl
  have hBridge3 : q11EdgeS001G029082F02LogY = N3.frac (-274313040583) (1924710214969) := rfl
  have hInt4 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274313040583 : Int) * (-274313040583 : Int) * (3704509411606014191670961 : Int) = (75247644233890604979889 : Int) * 1924710214969 * 1924710214969 := rfl
  have hBridge8 : (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) = N3.frac (75247644233890604979889) (3704509411606014191670961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F02LogY ^ 2) = (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) := pow_two q11EdgeS001G029082F02LogY
  have hBridge10 : (q11EdgeS001G029082F02LogY ^ 2) = N3.frac (75247644233890604979889) (3704509411606014191670961) := hBridge9.trans hBridge8
  have hInt11 : (50838427342559614814332303624815247414607446787673987550126932115397713681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (188331432561760622360053183348607845085504701954457842347502281707087739412993332489720212440117441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (426067810359327299905504810316303281932862969488981879823898674372369 : Int) * (75247644233890604979889 : Int) * (188331432561760622360053183348607845085504701954457842347502281707087739412993332489720212440117441 : Int) = (32060599013431430670170339440747248341806513363381484428362215667899985771148954452942287041 : Int) * 50838427342559614814332303624815247414607446787673987550126932115397713681 * 3704509411606014191670961 := rfl
  have hBridge15 : (q11EdgeS001G029082F02LogP3 * (q11EdgeS001G029082F02LogY ^ 2)) = N3.frac (32060599013431430670170339440747248341806513363381484428362215667899985771148954452942287041) (188331432561760622360053183348607845085504701954457842347502281707087739412993332489720212440117441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (188331432561760622360053183348607845085504701954457842347502281707087739412993332489720212440117441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (188331432561760622360053183348607845085504701954457842347502281707087739412993332489720212440117441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32060599013431430670170339440747248341806513363381484428362215667899985771148954452942287041 : Int) * 188331432561760622360053183348607845085504701954457842347502281707087739412993332489720212440117441 = (32060599013431430670170339440747248341806513363381484428362215667899985771148954452942287041 : Int) * 188331432561760622360053183348607845085504701954457842347502281707087739412993332489720212440117441 := rfl
  have hBridge19 : (q11EdgeS001G029082F02LogP3 * (q11EdgeS001G029082F02LogY ^ 2)) = q11EdgeS001G029082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F02LogY ^ 2) 3 q11EdgeS001G029082F02LogP3 q11EdgeS001G029082F02LogP4 q11EdgeS001G029082F02LogP3_exact hBridge19
theorem q11EdgeS001G029082F02LogP5_exact : (q11EdgeS001G029082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G029082F02LogP5 := by
  have hBridge1 : q11EdgeS001G029082F02LogP5 = N3.frac (2412484548488112412748768860299084679847786704706476868556752956126113105279296227855499856079520327100027470318449) (697675564426285585132183515593681865430987166243549896507118743429771800536846769691273853742767563848618321411638869330801) := rfl
  have hBridge2 : q11EdgeS001G029082F02LogP4 = N3.frac (32060599013431430670170339440747248341806513363381484428362215667899985771148954452942287041) (188331432561760622360053183348607845085504701954457842347502281707087739412993332489720212440117441) := rfl
  have hBridge3 : q11EdgeS001G029082F02LogY = N3.frac (-274313040583) (1924710214969) := rfl
  have hInt4 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274313040583 : Int) * (-274313040583 : Int) * (3704509411606014191670961 : Int) = (75247644233890604979889 : Int) * 1924710214969 * 1924710214969 := rfl
  have hBridge8 : (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) = N3.frac (75247644233890604979889) (3704509411606014191670961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F02LogY ^ 2) = (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) := pow_two q11EdgeS001G029082F02LogY
  have hBridge10 : (q11EdgeS001G029082F02LogY ^ 2) = N3.frac (75247644233890604979889) (3704509411606014191670961) := hBridge9.trans hBridge8
  have hInt11 : (188331432561760622360053183348607845085504701954457842347502281707087739412993332489720212440117441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (697675564426285585132183515593681865430987166243549896507118743429771800536846769691273853742767563848618321411638869330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32060599013431430670170339440747248341806513363381484428362215667899985771148954452942287041 : Int) * (75247644233890604979889 : Int) * (697675564426285585132183515593681865430987166243549896507118743429771800536846769691273853742767563848618321411638869330801 : Int) = (2412484548488112412748768860299084679847786704706476868556752956126113105279296227855499856079520327100027470318449 : Int) * 188331432561760622360053183348607845085504701954457842347502281707087739412993332489720212440117441 * 3704509411606014191670961 := rfl
  have hBridge15 : (q11EdgeS001G029082F02LogP4 * (q11EdgeS001G029082F02LogY ^ 2)) = N3.frac (2412484548488112412748768860299084679847786704706476868556752956126113105279296227855499856079520327100027470318449) (697675564426285585132183515593681865430987166243549896507118743429771800536846769691273853742767563848618321411638869330801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (697675564426285585132183515593681865430987166243549896507118743429771800536846769691273853742767563848618321411638869330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (697675564426285585132183515593681865430987166243549896507118743429771800536846769691273853742767563848618321411638869330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2412484548488112412748768860299084679847786704706476868556752956126113105279296227855499856079520327100027470318449 : Int) * 697675564426285585132183515593681865430987166243549896507118743429771800536846769691273853742767563848618321411638869330801 = (2412484548488112412748768860299084679847786704706476868556752956126113105279296227855499856079520327100027470318449 : Int) * 697675564426285585132183515593681865430987166243549896507118743429771800536846769691273853742767563848618321411638869330801 := rfl
  have hBridge19 : (q11EdgeS001G029082F02LogP4 * (q11EdgeS001G029082F02LogY ^ 2)) = q11EdgeS001G029082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F02LogY ^ 2) 4 q11EdgeS001G029082F02LogP4 q11EdgeS001G029082F02LogP5 q11EdgeS001G029082F02LogP4_exact hBridge19
theorem q11EdgeS001G029082F02LogP6_exact : (q11EdgeS001G029082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G029082F02LogP6 := by
  have hBridge1 : q11EdgeS001G029082F02LogP6 = N3.frac (181533779024391691617019391409246090522763134310041344177728724025417847490121194915764564659391768741836399286351304235248926816070672161) (2584545694664713059120192444887726546381043512566235041652605393079917825822006332813607233653743903136952354504301342294836681602545706802054569761) := rfl
  have hBridge2 : q11EdgeS001G029082F02LogP5 = N3.frac (2412484548488112412748768860299084679847786704706476868556752956126113105279296227855499856079520327100027470318449) (697675564426285585132183515593681865430987166243549896507118743429771800536846769691273853742767563848618321411638869330801) := rfl
  have hBridge3 : q11EdgeS001G029082F02LogY = N3.frac (-274313040583) (1924710214969) := rfl
  have hInt4 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274313040583 : Int) * (-274313040583 : Int) * (3704509411606014191670961 : Int) = (75247644233890604979889 : Int) * 1924710214969 * 1924710214969 := rfl
  have hBridge8 : (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) = N3.frac (75247644233890604979889) (3704509411606014191670961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F02LogY ^ 2) = (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) := pow_two q11EdgeS001G029082F02LogY
  have hBridge10 : (q11EdgeS001G029082F02LogY ^ 2) = N3.frac (75247644233890604979889) (3704509411606014191670961) := hBridge9.trans hBridge8
  have hInt11 : (697675564426285585132183515593681865430987166243549896507118743429771800536846769691273853742767563848618321411638869330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2584545694664713059120192444887726546381043512566235041652605393079917825822006332813607233653743903136952354504301342294836681602545706802054569761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2412484548488112412748768860299084679847786704706476868556752956126113105279296227855499856079520327100027470318449 : Int) * (75247644233890604979889 : Int) * (2584545694664713059120192444887726546381043512566235041652605393079917825822006332813607233653743903136952354504301342294836681602545706802054569761 : Int) = (181533779024391691617019391409246090522763134310041344177728724025417847490121194915764564659391768741836399286351304235248926816070672161 : Int) * 697675564426285585132183515593681865430987166243549896507118743429771800536846769691273853742767563848618321411638869330801 * 3704509411606014191670961 := rfl
  have hBridge15 : (q11EdgeS001G029082F02LogP5 * (q11EdgeS001G029082F02LogY ^ 2)) = N3.frac (181533779024391691617019391409246090522763134310041344177728724025417847490121194915764564659391768741836399286351304235248926816070672161) (2584545694664713059120192444887726546381043512566235041652605393079917825822006332813607233653743903136952354504301342294836681602545706802054569761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2584545694664713059120192444887726546381043512566235041652605393079917825822006332813607233653743903136952354504301342294836681602545706802054569761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2584545694664713059120192444887726546381043512566235041652605393079917825822006332813607233653743903136952354504301342294836681602545706802054569761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (181533779024391691617019391409246090522763134310041344177728724025417847490121194915764564659391768741836399286351304235248926816070672161 : Int) * 2584545694664713059120192444887726546381043512566235041652605393079917825822006332813607233653743903136952354504301342294836681602545706802054569761 = (181533779024391691617019391409246090522763134310041344177728724025417847490121194915764564659391768741836399286351304235248926816070672161 : Int) * 2584545694664713059120192444887726546381043512566235041652605393079917825822006332813607233653743903136952354504301342294836681602545706802054569761 := rfl
  have hBridge19 : (q11EdgeS001G029082F02LogP5 * (q11EdgeS001G029082F02LogY ^ 2)) = q11EdgeS001G029082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F02LogY ^ 2) 5 q11EdgeS001G029082F02LogP5 q11EdgeS001G029082F02LogP6 q11EdgeS001G029082F02LogP5_exact hBridge19
def q11EdgeS001G029082F02LogPositive : QI := ⟨((1747530018729 : Rat) / 549755813888), ((3495060037505 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G029082F02LogPositive_exact : logPos q11EdgeS001G029082F02LogArgument q11EdgeS001G029082F02LogK = q11EdgeS001G029082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G029082F02LogArgument q11EdgeS001G029082F02LogK q11EdgeS001G029082F02LogDown q11EdgeS001G029082F02LogUp q11EdgeS001G029082F02LogY q11EdgeS001G029082F02LogH0 q11EdgeS001G029082F02LogP6 q11EdgeS001G029082F02LogPositive
    q11EdgeS001G029082F02LogDown_exact q11EdgeS001G029082F02LogUp_exact q11EdgeS001G029082F02LogY_exact q11EdgeS001G029082F02LogH0_exact q11EdgeS001G029082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F02LogDown = N3.frac (825198587193) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G029082F02LogUp = N3.frac (412599293597) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G029082F02LogY = N3.frac (-274313040583) (1924710214969) := rfl
  have hBridge7 : q11EdgeS001G029082F02LogH0 = N3.frac (2434016335568288657576865287429786572332835908177918670648746254594299534972868946238763499589289967209798379453211190262291628) (2417445830737079552483015881532107663718370531033900391397166445984159288860174056980263903218689608735462483691328682231225465) := rfl
  have hBridge8 : q11EdgeS001G029082F02LogP6 = N3.frac (181533779024391691617019391409246090522763134310041344177728724025417847490121194915764564659391768741836399286351304235248926816070672161) (2584545694664713059120192444887726546381043512566235041652605393079917825822006332813607233653743903136952354504301342294836681602545706802054569761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (825198587193 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825198587192 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G029082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1924710214969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1924710214968 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-274313040583 : Int) * 1 < (0 : Int) * 1924710214969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274313040582 rfl
  have hBridge16 : q11EdgeS001G029082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G029082F02LogY) = N3.frac (274313040583) (1924710214969) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-274313040583) (1924710214969))
  have hInt18 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2417445830737079552483015881532107663718370531033900391397166445984159288860174056980263903218689608735462483691328682231225465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4652882684553877173178839815065103978511037306660653108152573468507644951630803776193240592154395087847718497239171884618497455304456985585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-274313040583 : Int) * (2434016335568288657576865287429786572332835908177918670648746254594299534972868946238763499589289967209798379453211190262291628 : Int) * (4652882684553877173178839815065103978511037306660653108152573468507644951630803776193240592154395087847718497239171884618497455304456985585 : Int) = (-667682421838428912893741238032651003779365681463489065886142942274595338537470627053534377070576002607376162138196354584089737766145139124 : Int) * 1924710214969 * 2417445830737079552483015881532107663718370531033900391397166445984159288860174056980263903218689608735462483691328682231225465 := rfl
  have hBridge22 : (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogH0) = N3.frac (-667682421838428912893741238032651003779365681463489065886142942274595338537470627053534377070576002607376162138196354584089737766145139124) (4652882684553877173178839815065103978511037306660653108152573468507644951630803776193240592154395087847718497239171884618497455304456985585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4652882684553877173178839815065103978511037306660653108152573468507644951630803776193240592154395087847718497239171884618497455304456985585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4652882684553877173178839815065103978511037306660653108152573468507644951630803776193240592154395087847718497239171884618497455304456985585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-667682421838428912893741238032651003779365681463489065886142942274595338537470627053534377070576002607376162138196354584089737766145139124 : Int) * (4652882684553877173178839815065103978511037306660653108152573468507644951630803776193240592154395087847718497239171884618497455304456985585 : Int) = (-1335364843676857825787482476065302007558731362926978131772285884549190677074941254107068754141152005214752324276392709168179475532290278248 : Int) * 1 * 4652882684553877173178839815065103978511037306660653108152573468507644951630803776193240592154395087847718497239171884618497455304456985585 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogH0)) = N3.frac (-1335364843676857825787482476065302007558731362926978131772285884549190677074941254107068754141152005214752324276392709168179475532290278248) (4652882684553877173178839815065103978511037306660653108152573468507644951630803776193240592154395087847718497239171884618497455304456985585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2584545694664713059120192444887726546381043512566235041652605393079917825822006332813607233653743903136952354504301342294836681602545706802054569761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4974501499575323308397927206608505846154746208057901099870166795133777383534728907960557337294030839118396679685484531963450361225982354756630496495563116952409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (274313040583 : Int) * (181533779024391691617019391409246090522763134310041344177728724025417847490121194915764564659391768741836399286351304235248926816070672161 : Int) * (4974501499575323308397927206608505846154746208057901099870166795133777383534728907960557337294030839118396679685484531963450361225982354756630496495563116952409 : Int) = (49797082892703312249427461209142484391004815347286650949833170238349253122090120032516578291885061830975519047383477556678818640803991269096481309863 : Int) * 1924710214969 * 2584545694664713059120192444887726546381043512566235041652605393079917825822006332813607233653743903136952354504301342294836681602545706802054569761 := rfl
  have hBridge32 : ((-q11EdgeS001G029082F02LogY) * q11EdgeS001G029082F02LogP6) = N3.frac (49797082892703312249427461209142484391004815347286650949833170238349253122090120032516578291885061830975519047383477556678818640803991269096481309863) (4974501499575323308397927206608505846154746208057901099870166795133777383534728907960557337294030839118396679685484531963450361225982354756630496495563116952409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1924710214969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-274313040583 : Int) * (-274313040583 : Int) * (3704509411606014191670961 : Int) = (75247644233890604979889 : Int) * 1924710214969 * 1924710214969 := rfl
  have hBridge37 : (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) = N3.frac (75247644233890604979889) (3704509411606014191670961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G029082F02LogY ^ 2) = (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogY) := pow_two q11EdgeS001G029082F02LogY
  have hBridge39 : (q11EdgeS001G029082F02LogY ^ 2) = N3.frac (75247644233890604979889) (3704509411606014191670961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3704509411606014191670961 - (75247644233890604979889 : Int) * 1) * (3704509411606014191670961 : Int) = (3629261767372123586691072 : Int) * 1 * 3704509411606014191670961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G029082F02LogY ^ 2)) = N3.frac (3629261767372123586691072) (3704509411606014191670961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4974501499575323308397927206608505846154746208057901099870166795133777383534728907960557337294030839118396679685484531963450361225982354756630496495563116952409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3704509411606014191670961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4873457210712598923307640323434344121851182623144943275162994050565583465844438269628144111460652005389034109223902374270568096456548222258745788567331083911168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3629261767372123586691072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (49797082892703312249427461209142484391004815347286650949833170238349253122090120032516578291885061830975519047383477556678818640803991269096481309863 : Int) * 3704509411606014191670961 * (4873457210712598923307640323434344121851182623144943275162994050565583465844438269628144111460652005389034109223902374270568096456548222258745788567331083911168 : Int) = (49797082892703312249427461209142484391004815347286650949833170238349253122090120032516578291885061830975519047383477556678818640803991269096481309863 : Int) * 4974501499575323308397927206608505846154746208057901099870166795133777383534728907960557337294030839118396679685484531963450361225982354756630496495563116952409 * (3629261767372123586691072 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G029082F02LogY) * q11EdgeS001G029082F02LogP6) / ((1 : Rat) - (q11EdgeS001G029082F02LogY ^ 2))) = N3.frac (49797082892703312249427461209142484391004815347286650949833170238349253122090120032516578291885061830975519047383477556678818640803991269096481309863) (4873457210712598923307640323434344121851182623144943275162994050565583465844438269628144111460652005389034109223902374270568096456548222258745788567331083911168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4873457210712598923307640323434344121851182623144943275162994050565583465844438269628144111460652005389034109223902374270568096456548222258745788567331083911168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2436728605356299461653820161717172060925591311572471637581497025282791732922219134814072055730326002694517054611951187135284048228274111129372894283665541955584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (49797082892703312249427461209142484391004815347286650949833170238349253122090120032516578291885061830975519047383477556678818640803991269096481309863 : Int) * (2436728605356299461653820161717172060925591311572471637581497025282791732922219134814072055730326002694517054611951187135284048228274111129372894283665541955584 : Int) = (49797082892703312249427461209142484391004815347286650949833170238349253122090120032516578291885061830975519047383477556678818640803991269096481309863 : Int) * 1 * 4873457210712598923307640323434344121851182623144943275162994050565583465844438269628144111460652005389034109223902374270568096456548222258745788567331083911168 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G029082F02LogY) * q11EdgeS001G029082F02LogP6) / ((1 : Rat) - (q11EdgeS001G029082F02LogY ^ 2)))) = N3.frac (49797082892703312249427461209142484391004815347286650949833170238349253122090120032516578291885061830975519047383477556678818640803991269096481309863) (2436728605356299461653820161717172060925591311572471637581497025282791732922219134814072055730326002694517054611951187135284048228274111129372894283665541955584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G029082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G029082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G029082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G029082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((412599293597 : Int) * 1099511627776 - (825198587193 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G029082F02LogUp - q11EdgeS001G029082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (825198587193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (825198587193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (825198587193 : Int) = (1 : Int) * 1099511627776 * (825198587193 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G029082F02LogUp - q11EdgeS001G029082F02LogDown) / q11EdgeS001G029082F02LogDown) = N3.frac (1) (825198587193) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4652882684553877173178839815065103978511037306660653108152573468507644951630803776193240592154395087847718497239171884618497455304456985585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2436728605356299461653820161717172060925591311572471637581497025282791732922219134814072055730326002694517054611951187135284048228274111129372894283665541955584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2814421539186525878210162286783333730369057964866204741406629064201624451525163100710253224368526533112167198076803621141253075703656598354425692897633700958699520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1335364843676857825787482476065302007558731362926978131772285884549190677074941254107068754141152005214752324276392709168179475532290278248 : Int) * 2436728605356299461653820161717172060925591311572471637581497025282791732922219134814072055730326002694517054611951187135284048228274111129372894283665541955584 - (49797082892703312249427461209142484391004815347286650949833170238349253122090120032516578291885061830975519047383477556678818640803991269096481309863 : Int) * 4652882684553877173178839815065103978511037306660653108152573468507644951630803776193240592154395087847718497239171884618497455304456985585) * (2814421539186525878210162286783333730369057964866204741406629064201624451525163100710253224368526533112167198076803621141253075703656598354425692897633700958699520 : Int) = (-807731428832394391573647630674746703634798767041583487698937293508308969184741998399329052579223206086981127628799480103221178555581763301496174560078846662458741 : Int) * 4652882684553877173178839815065103978511037306660653108152573468507644951630803776193240592154395087847718497239171884618497455304456985585 * 2436728605356299461653820161717172060925591311572471637581497025282791732922219134814072055730326002694517054611951187135284048228274111129372894283665541955584 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082F02LogY) * q11EdgeS001G029082F02LogP6) / ((1 : Rat) - (q11EdgeS001G029082F02LogY ^ 2))))) = N3.frac (-807731428832394391573647630674746703634798767041583487698937293508308969184741998399329052579223206086981127628799480103221178555581763301496174560078846662458741) (2814421539186525878210162286783333730369057964866204741406629064201624451525163100710253224368526533112167198076803621141253075703656598354425692897633700958699520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G029082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2814421539186525878210162286783333730369057964866204741406629064201624451525163100710253224368526533112167198076803621141253075703656598354425692897633700958699520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (53680830749254720272258039222399401290303382203411192730076390537292946844580900205807747351999788915866226159607002661538182748864299742783082826569246310400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-807731428832394391573647630674746703634798767041583487698937293508308969184741998399329052579223206086981127628799480103221178555581763301496174560078846662458741 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 2814421539186525878210162286783333730369057964866204741406629064201624451525163100710253224368526533112167198076803621141253075703656598354425692897633700958699520) * (53680830749254720272258039222399401290303382203411192730076390537292946844580900205807747351999788915866226159607002661538182748864299742783082826569246310400000000000000000000 : Int) = (170637328055176083350499776233953159838095782230902405548921779574312260563477407856063135054559772505563316872553321369338745722721550971550988540974392585839676146106667734559 : Int) * 2814421539186525878210162286783333730369057964866204741406629064201624451525163100710253224368526533112167198076803621141253075703656598354425692897633700958699520 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082F02LogY) * q11EdgeS001G029082F02LogP6) / ((1 : Rat) - (q11EdgeS001G029082F02LogY ^ 2))))) + ((q11EdgeS001G029082F02LogK : Rat) * L2.lo)) = N3.frac (170637328055176083350499776233953159838095782230902405548921779574312260563477407856063135054559772505563316872553321369338745722721550971550988540974392585839676146106667734559) (53680830749254720272258039222399401290303382203411192730076390537292946844580900205807747351999788915866226159607002661538182748864299742783082826569246310400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4652882684553877173178839815065103978511037306660653108152573468507644951630803776193240592154395087847718497239171884618497455304456985585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2436728605356299461653820161717172060925591311572471637581497025282791732922219134814072055730326002694517054611951187135284048228274111129372894283665541955584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2814421539186525878210162286783333730369057964866204741406629064201624451525163100710253224368526533112167198076803621141253075703656598354425692897633700958699520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1335364843676857825787482476065302007558731362926978131772285884549190677074941254107068754141152005214752324276392709168179475532290278248 : Int) * 2436728605356299461653820161717172060925591311572471637581497025282791732922219134814072055730326002694517054611951187135284048228274111129372894283665541955584 + (49797082892703312249427461209142484391004815347286650949833170238349253122090120032516578291885061830975519047383477556678818640803991269096481309863 : Int) * 4652882684553877173178839815065103978511037306660653108152573468507644951630803776193240592154395087847718497239171884618497455304456985585) * (2814421539186525878210162286783333730369057964866204741406629064201624451525163100710253224368526533112167198076803621141253075703656598354425692897633700958699520 : Int) = (-807731428717363130091502979378569268241679628098362364246705129814194345934155223687300875304109910232726634799246031103765345399653692241238954728465974836675211 : Int) * 4652882684553877173178839815065103978511037306660653108152573468507644951630803776193240592154395087847718497239171884618497455304456985585 * 2436728605356299461653820161717172060925591311572471637581497025282791732922219134814072055730326002694517054611951187135284048228274111129372894283665541955584 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082F02LogY) * q11EdgeS001G029082F02LogP6) / ((1 : Rat) - (q11EdgeS001G029082F02LogY ^ 2))))) = N3.frac (-807731428717363130091502979378569268241679628098362364246705129814194345934155223687300875304109910232726634799246031103765345399653692241238954728465974836675211) (2814421539186525878210162286783333730369057964866204741406629064201624451525163100710253224368526533112167198076803621141253075703656598354425692897633700958699520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2814421539186525878210162286783333730369057964866204741406629064201624451525163100710253224368526533112167198076803621141253075703656598354425692897633700958699520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (825198587193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2814421539186525878210162286783333730369057964866204741406629064201624451525163100710253224368526533112167198076803621141253075703656598354425692897633700958699520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-807731428717363130091502979378569268241679628098362364246705129814194345934155223687300875304109910232726634799246031103765345399653692241238954728465974836675211 : Int) * 825198587193 + (1 : Int) * 2814421539186525878210162286783333730369057964866204741406629064201624451525163100710253224368526533112167198076803621141253075703656598354425692897633700958699520) * (2814421539186525878210162286783333730369057964866204741406629064201624451525163100710253224368526533112167198076803621141253075703656598354425692897633700958699520 : Int) = (-807731428713952531015273247229866711166065367243144121344152651423663606047140376371122306073612925192587916747411322116227167772422267045344876524540416491602571 : Int) * 2814421539186525878210162286783333730369057964866204741406629064201624451525163100710253224368526533112167198076803621141253075703656598354425692897633700958699520 * 825198587193 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082F02LogY) * q11EdgeS001G029082F02LogP6) / ((1 : Rat) - (q11EdgeS001G029082F02LogY ^ 2))))) + ((q11EdgeS001G029082F02LogUp - q11EdgeS001G029082F02LogDown) / q11EdgeS001G029082F02LogDown)) = N3.frac (-807731428713952531015273247229866711166065367243144121344152651423663606047140376371122306073612925192587916747411322116227167772422267045344876524540416491602571) (2814421539186525878210162286783333730369057964866204741406629064201624451525163100710253224368526533112167198076803621141253075703656598354425692897633700958699520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G029082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2814421539186525878210162286783333730369057964866204741406629064201624451525163100710253224368526533112167198076803621141253075703656598354425692897633700958699520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (53680830749254720272258039222399401290303382203411192730076390537292946844580900205807747351999788915866226159607002661538182748864299742783082826569246310400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-807731428713952531015273247229866711166065367243144121344152651423663606047140376371122306073612925192587916747411322116227167772422267045344876524540416491602571 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 2814421539186525878210162286783333730369057964866204741406629064201624451525163100710253224368526533112167198076803621141253075703656598354425692897633700958699520) * (53680830749254720272258039222399401290303382203411192730076390537292946844580900205807747351999788915866226159607002661538182748864299742783082826569246310400000000000000000000 : Int) = (170637328057435182558806021868810578315340811894605485440253069474309521359922010199607425001368322317841005414027297326304284639758437460691643360731028502790441726560314747361 : Int) * 2814421539186525878210162286783333730369057964866204741406629064201624451525163100710253224368526533112167198076803621141253075703656598354425692897633700958699520 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082F02LogY) * q11EdgeS001G029082F02LogP6) / ((1 : Rat) - (q11EdgeS001G029082F02LogY ^ 2))))) + ((q11EdgeS001G029082F02LogUp - q11EdgeS001G029082F02LogDown) / q11EdgeS001G029082F02LogDown)) + ((q11EdgeS001G029082F02LogK : Rat) * L2.hi)) = N3.frac (170637328057435182558806021868810578315340811894605485440253069474309521359922010199607425001368322317841005414027297326304284639758437460691643360731028502790441726560314747361) (53680830749254720272258039222399401290303382203411192730076390537292946844580900205807747351999788915866226159607002661538182748864299742783082826569246310400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (53680830749254720272258039222399401290303382203411192730076390537292946844580900205807747351999788915866226159607002661538182748864299742783082826569246310400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3495060037458 : Int) * 53680830749254720272258039222399401290303382203411192730076390537292946844580900205807747351999788915866226159607002661538182748864299742783082826569246310400000000000000000000 ≤ (170637328055176083350499776233953159838095782230902405548921779574312260563477407856063135054559772505563316872553321369338745722721550971550988540974392585839676146106667734559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27206906670766387236713106598889600861106775931833866978218423323171709199242565637759479184666938461637707362142912192821191555000449070851137931995832207220645752144379510784 rfl
  have hInt115 : (170637328055176083350499776233953159838095782230902405548921779574312260563477407856063135054559772505563316872553321369338745722721550971550988540974392585839676146106667734559 : Int) * 1099511627776 < ((3495060037458 : Int)+1) * 53680830749254720272258039222399401290303382203411192730076390537292946844580900205807747351999788915866226159607002661538182748864299742783082826569246310400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26473924078488333035544932623509800429196606271577325751857967214121237645338334568048268167332850454228518797464090468716991193863850671931944894573414103179354247855620489215 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082F02LogY) * q11EdgeS001G029082F02LogP6) / ((1 : Rat) - (q11EdgeS001G029082F02LogY ^ 2))))) + ((q11EdgeS001G029082F02LogK : Rat) * L2.lo))) = N3.frac (3495060037458) 1099511627776 := root129_rdn_cert (3495060037458 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (53680830749254720272258039222399401290303382203411192730076390537292946844580900205807747351999788915866226159607002661538182748864299742783082826569246310400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3495060037505 : Int)-1) * 53680830749254720272258039222399401290303382203411192730076390537292946844580900205807747351999788915866226159607002661538182748864299742783082826569246310400000000000000000000 < (170637328057435182558806021868810578315340811894605485440253069474309521359922010199607425001368322317841005414027297326304284639758437460691643360731028502790441726560314747361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41794540037322292602218017953418923050730429837158751022440934847691070507927760736184161324097206694585894806087809970368067417225789191987969134133115742803561313791310299135 rfl
  have hInt119 : (170637328057435182558806021868810578315340811894605485440253069474309521359922010199607425001368322317841005414027297326304284639758437460691643360731028502790441726560314747361 : Int) * 1099511627776 ≤ (3495060037505 : Int) * 53680830749254720272258039222399401290303382203411192730076390537292946844580900205807747351999788915866226159607002661538182748864299742783082826569246310400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11886290711932427670040021268980478239572952366252441707635455689601876336653139469623586027902582221280331353519192691170115331638510550795113692436130567596438686208689700864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082F02LogY) * q11EdgeS001G029082F02LogP6) / ((1 : Rat) - (q11EdgeS001G029082F02LogY ^ 2))))) + ((q11EdgeS001G029082F02LogUp - q11EdgeS001G029082F02LogDown) / q11EdgeS001G029082F02LogDown)) + ((q11EdgeS001G029082F02LogK : Rat) * L2.hi))) = N3.frac (3495060037505) 1099511627776 := root129_rup_cert (3495060037505 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G029082F02LogPositive.lo = N3.frac (1747530018729) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G029082F02LogPositive.hi = N3.frac (3495060037505) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3495060037458 : Int) * 549755813888 = (1747530018729 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082F02LogY) * q11EdgeS001G029082F02LogP6) / ((1 : Rat) - (q11EdgeS001G029082F02LogY ^ 2))))) + ((q11EdgeS001G029082F02LogK : Rat) * L2.lo))) = q11EdgeS001G029082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3495060037505 : Int) * 1099511627776 = (3495060037505 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G029082F02LogY * q11EdgeS001G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082F02LogY) * q11EdgeS001G029082F02LogP6) / ((1 : Rat) - (q11EdgeS001G029082F02LogY ^ 2))))) + ((q11EdgeS001G029082F02LogUp - q11EdgeS001G029082F02LogDown) / q11EdgeS001G029082F02LogDown)) + ((q11EdgeS001G029082F02LogK : Rat) * L2.hi))) = q11EdgeS001G029082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G029082F02LogValue : QI := ⟨((1747530018729 : Rat) / 549755813888), ((3495060037505 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G029082F02LogValue_exact : logI q11EdgeS001G029082F02LogArgument = q11EdgeS001G029082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G029082F02LogArgument q11EdgeS001G029082F02LogK q11EdgeS001G029082F02LogPositive q11EdgeS001G029082F02LogValue q11EdgeS001G029082F02LogK_exact q11EdgeS001G029082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F02LogArgument = N3.frac (3773965529267626470631354132456273050121) (157140923661208226299241533278025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (157140923661208226299241533278025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157140923661208226299241533278024999999 rfl
  have hInt7 : (0 : Int) * 157140923661208226299241533278025000000 < (3773965529267626470631354132456273050121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3773965529267626470631354132456273050120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G029082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082F02LogPositive.lo = N3.frac (1747530018729) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G029082F02LogPositive.hi = N3.frac (3495060037505) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G029082F02LogValue.lo = N3.frac (1747530018729) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G029082F02LogValue.hi = N3.frac (3495060037505) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1747530018729 : Int) * 549755813888 = (1747530018729 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G029082F02LogPositive.lo = q11EdgeS001G029082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3495060037505 : Int) * 1099511627776 = (3495060037505 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G029082F02LogPositive.hi = q11EdgeS001G029082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G029082F02AtanMagnitude : Rat := ((61413620666788724989 : Rat) / 1527326377500000000)
def q11EdgeS001G029082F02AtanReduced : Rat := ((1527326377500000000 : Rat) / 61413620666788724989)
def q11EdgeS001G029082F02AtanRatio : Rat := ((1527326377500000000 : Rat) / 61413620666788724989)
def q11EdgeS001G029082F02AtanDown : Rat := ((6836077621 : Rat) / 274877906944)
def q11EdgeS001G029082F02AtanUp : Rat := ((27344310485 : Rat) / 1099511627776)
def q11EdgeS001G029082F02AtanIndex : Nat := 0
theorem q11EdgeS001G029082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G029082F02AtanArgument = q11EdgeS001G029082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G029082F02AtanArgument = N3.frac (61413620666788724989) (1527326377500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt5 : (0 : Int) * 1527326377500000000 ≤ (61413620666788724989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61413620666788724989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G029082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G029082F02AtanMagnitude = N3.frac (61413620666788724989) (1527326377500000000) := rfl
  have hInt8 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (61413620666788724989 : Int) * 1527326377500000000 = (61413620666788724989 : Int) * 1527326377500000000 := rfl
  have hBridge11 : q11EdgeS001G029082F02AtanArgument = q11EdgeS001G029082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G029082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G029082F02AtanMagnitude = q11EdgeS001G029082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G029082F02AtanMagnitude = N3.frac (61413620666788724989) (1527326377500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt5 : (1 : Int) * 1527326377500000000 < (61413620666788724989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59886294289288724988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G029082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61413620666788724989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (61413620666788724989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1527326377500000000 * (61413620666788724989 : Int) = (1527326377500000000 : Int) * 1 * (61413620666788724989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G029082F02AtanMagnitude) = N3.frac (1527326377500000000) (61413620666788724989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G029082F02AtanReduced = N3.frac (1527326377500000000) (61413620666788724989) := rfl
  have hInt14 : (61413620666788724989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (61413620666788724989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1527326377500000000 : Int) * 61413620666788724989 = (1527326377500000000 : Int) * 61413620666788724989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G029082F02AtanMagnitude) = q11EdgeS001G029082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G029082F02AtanIndex_exact : atIdx q11EdgeS001G029082F02AtanReduced = q11EdgeS001G029082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G029082F02AtanReduced = N3.frac (1527326377500000000) (61413620666788724989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (61413620666788724989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61413620666788724988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1527326377500000000 : Int) * 8 < (1 : Int) * 61413620666788724989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49195009646788724988 rfl
  have hBridge13 : q11EdgeS001G029082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G029082F02AtanIndex]
theorem q11EdgeS001G029082F02AtanRatio_exact : (q11EdgeS001G029082F02AtanReduced - (q11EdgeS001G029082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G029082F02AtanReduced * ((q11EdgeS001G029082F02AtanIndex : Rat) / 4)) = q11EdgeS001G029082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G029082F02AtanReduced = N3.frac (1527326377500000000) (61413620666788724989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G029082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G029082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G029082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G029082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (61413620666788724989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61413620666788724989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1527326377500000000 : Int) * 1 - (0 : Int) * 61413620666788724989) * (61413620666788724989 : Int) = (1527326377500000000 : Int) * 61413620666788724989 * 1 := rfl
  have hBridge16 : (q11EdgeS001G029082F02AtanReduced - ((q11EdgeS001G029082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1527326377500000000) (61413620666788724989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (61413620666788724989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1527326377500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 61413620666788724989 * 1 := rfl
  have hBridge22 : (q11EdgeS001G029082F02AtanReduced * ((q11EdgeS001G029082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G029082F02AtanReduced * ((q11EdgeS001G029082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (61413620666788724989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61413620666788724989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1527326377500000000 : Int) * 1 * (61413620666788724989 : Int) = (1527326377500000000 : Int) * 61413620666788724989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082F02AtanReduced - ((q11EdgeS001G029082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082F02AtanReduced * ((q11EdgeS001G029082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1527326377500000000) (61413620666788724989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G029082F02AtanRatio = N3.frac (1527326377500000000) (61413620666788724989) := rfl
  have hInt35 : (61413620666788724989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (61413620666788724989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1527326377500000000 : Int) * 61413620666788724989 = (1527326377500000000 : Int) * 61413620666788724989 := rfl
  have hBridge38 : ((q11EdgeS001G029082F02AtanReduced - ((q11EdgeS001G029082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082F02AtanReduced * ((q11EdgeS001G029082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G029082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G029082F02AtanDown_exact : rdn q11EdgeS001G029082F02AtanRatio = q11EdgeS001G029082F02AtanDown := by
  have hBridge1 : q11EdgeS001G029082F02AtanRatio = N3.frac (1527326377500000000) (61413620666788724989) := rfl
  have hInt2 : 0 < (61413620666788724989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27344310484 : Int) * 61413620666788724989 ≤ (1527326377500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10976458110294515324 rfl
  have hInt4 : (1527326377500000000 : Int) * 1099511627776 < ((27344310484 : Int)+1) * 61413620666788724989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50437162556494209664 rfl
  have hBridge5 : (rdn q11EdgeS001G029082F02AtanRatio) = N3.frac (27344310484) 1099511627776 := root129_rdn_cert (27344310484 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082F02AtanDown = N3.frac (6836077621) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27344310484 : Int) * 274877906944 = (6836077621 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G029082F02AtanRatio) = q11EdgeS001G029082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G029082F02AtanUp_exact : rup q11EdgeS001G029082F02AtanRatio = q11EdgeS001G029082F02AtanUp := by
  have hBridge1 : q11EdgeS001G029082F02AtanRatio = N3.frac (1527326377500000000) (61413620666788724989) := rfl
  have hInt2 : 0 < (61413620666788724989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27344310485 : Int)-1) * 61413620666788724989 < (1527326377500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10976458110294515323 rfl
  have hInt4 : (1527326377500000000 : Int) * 1099511627776 ≤ (27344310485 : Int) * 61413620666788724989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50437162556494209665 rfl
  have hBridge5 : (rup q11EdgeS001G029082F02AtanRatio) = N3.frac (27344310485) 1099511627776 := root129_rup_cert (27344310485 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082F02AtanUp = N3.frac (27344310485) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27344310485 : Int) * 1099511627776 = (27344310485 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G029082F02AtanRatio) = q11EdgeS001G029082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G029082F02AtanH0 : Rat := ((8531238421796451994359274523505484289816825916589366856144801237015012590946395520149520632079991774192913854511063933 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G029082F02AtanH1 : Rat := ((37630461338980884622027666325620746907924515544673071828461013626946797426156832785947756801627 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G029082F02AtanH2 : Rat := ((298799889946949518812177098291941894161623569590231717062605073798910733 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G029082F02AtanH3 : Rat := ((564918339447762826939494936081685412004754839055 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G029082F02AtanH4 : Rat := ((830715913369894524433727 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G029082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082F02AtanP1 : Rat := ((46731957240337019641 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G029082F02AtanP2 : Rat := ((2183875827512687592504617883918419768881 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G029082F02AtanP3 : Rat := ((102056791789528541177781251349185936897797940152235577591721 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G029082F02AtanP4 : Rat := ((4769313629994226009410171332630839066423464999449896617903653869717429455992161 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G029082F02AtanP5 : Rat := ((222879360622646703686049025219342466521694623054624003598384840435048447819902558473896943399034201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G029082F02AtanP6 : Rat := ((10415588750371180254386747359640099385595787401249803161010826201357617427951319895270622408002220794164905066167741841 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G029082F02AtanH6_exact : hsum (-q11EdgeS001G029082F02AtanDown ^ 2) 6 0 = q11EdgeS001G029082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G029082F02AtanDown = N3.frac (6836077621) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6836077621 : Int) * (6836077621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46731957240337019641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F02AtanDown ^ 2) = (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) := pow_two q11EdgeS001G029082F02AtanDown
  have hBridge8 : (q11EdgeS001G029082F02AtanDown ^ 2) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F02AtanDown ^ 2)) = N3.frac (-46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G029082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G029082F02AtanH5_exact : hsum (-q11EdgeS001G029082F02AtanDown ^ 2) 5 1 = q11EdgeS001G029082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G029082F02AtanDown = N3.frac (6836077621) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6836077621 : Int) * (6836077621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46731957240337019641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F02AtanDown ^ 2) = (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) := pow_two q11EdgeS001G029082F02AtanDown
  have hBridge8 : (q11EdgeS001G029082F02AtanDown ^ 2) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F02AtanDown ^ 2)) = N3.frac (-46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-46731957240337019641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F02AtanDown ^ 2)) * q11EdgeS001G029082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082F02AtanDown ^ 2)) * q11EdgeS001G029082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082F02AtanDown ^ 2)) * q11EdgeS001G029082F02AtanH6)) = q11EdgeS001G029082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F02AtanDown ^ 2) 5 0 q11EdgeS001G029082F02AtanH6 q11EdgeS001G029082F02AtanH5 q11EdgeS001G029082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_05a2127f17ae9464 : q11EdgeS001G029082F02AtanH4 = N3.frac (830715913369894524433727) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G029082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F02AtanH4_exact : hsum (-q11EdgeS001G029082F02AtanDown ^ 2) 4 2 = q11EdgeS001G029082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G029082F02AtanDown = N3.frac (6836077621) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6836077621 : Int) * (6836077621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46731957240337019641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F02AtanDown ^ 2) = (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) := pow_two q11EdgeS001G029082F02AtanDown
  have hBridge8 : (q11EdgeS001G029082F02AtanDown ^ 2) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F02AtanDown ^ 2)) = N3.frac (-46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F02AtanH4 = N3.frac (830715913369894524433727) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_05a2127f17ae9464
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-46731957240337019641 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-46731957240337019641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F02AtanDown ^ 2)) * q11EdgeS001G029082F02AtanH5) = N3.frac (-46731957240337019641) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-46731957240337019641 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830715913369894524433727 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082F02AtanDown ^ 2)) * q11EdgeS001G029082F02AtanH5)) = N3.frac (830715913369894524433727) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830715913369894524433727 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830715913369894524433727 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082F02AtanDown ^ 2)) * q11EdgeS001G029082F02AtanH5)) = q11EdgeS001G029082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F02AtanDown ^ 2) 4 1 q11EdgeS001G029082F02AtanH5 q11EdgeS001G029082F02AtanH4 q11EdgeS001G029082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0bea3ea816887b10 : q11EdgeS001G029082F02AtanH3 = N3.frac (564918339447762826939494936081685412004754839055) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G029082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F02AtanH3_exact : hsum (-q11EdgeS001G029082F02AtanDown ^ 2) 3 3 = q11EdgeS001G029082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G029082F02AtanDown = N3.frac (6836077621) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6836077621 : Int) * (6836077621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46731957240337019641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F02AtanDown ^ 2) = (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) := pow_two q11EdgeS001G029082F02AtanDown
  have hBridge8 : (q11EdgeS001G029082F02AtanDown ^ 2) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F02AtanDown ^ 2)) = N3.frac (-46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F02AtanH3 = N3.frac (564918339447762826939494936081685412004754839055) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0bea3ea816887b10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F02AtanH4 = N3.frac (830715913369894524433727) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_05a2127f17ae9464
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-46731957240337019641 : Int) * (830715913369894524433727 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-38820980542469422798043974330666000401832007 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F02AtanDown ^ 2)) * q11EdgeS001G029082F02AtanH4) = N3.frac (-38820980542469422798043974330666000401832007) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-38820980542469422798043974330666000401832007 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564918339447762826939494936081685412004754839055 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082F02AtanDown ^ 2)) * q11EdgeS001G029082F02AtanH4)) = N3.frac (564918339447762826939494936081685412004754839055) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564918339447762826939494936081685412004754839055 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564918339447762826939494936081685412004754839055 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082F02AtanDown ^ 2)) * q11EdgeS001G029082F02AtanH4)) = q11EdgeS001G029082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F02AtanDown ^ 2) 3 2 q11EdgeS001G029082F02AtanH4 q11EdgeS001G029082F02AtanH3 q11EdgeS001G029082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_58a0159adb96ff27 : q11EdgeS001G029082F02AtanH2 = N3.frac (298799889946949518812177098291941894161623569590231717062605073798910733) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G029082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F02AtanH2_exact : hsum (-q11EdgeS001G029082F02AtanDown ^ 2) 2 4 = q11EdgeS001G029082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G029082F02AtanDown = N3.frac (6836077621) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6836077621 : Int) * (6836077621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46731957240337019641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F02AtanDown ^ 2) = (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) := pow_two q11EdgeS001G029082F02AtanDown
  have hBridge8 : (q11EdgeS001G029082F02AtanDown ^ 2) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F02AtanDown ^ 2)) = N3.frac (-46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F02AtanH2 = N3.frac (298799889946949518812177098291941894161623569590231717062605073798910733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_58a0159adb96ff27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F02AtanH3 = N3.frac (564918339447762826939494936081685412004754839055) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0bea3ea816887b10
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-46731957240337019641 : Int) * (564918339447762826939494936081685412004754839055 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-26399739683355046218152998586354149533017553379630121574351328879255 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F02AtanDown ^ 2)) * q11EdgeS001G029082F02AtanH3) = N3.frac (-26399739683355046218152998586354149533017553379630121574351328879255) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-26399739683355046218152998586354149533017553379630121574351328879255 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298799889946949518812177098291941894161623569590231717062605073798910733 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082F02AtanDown ^ 2)) * q11EdgeS001G029082F02AtanH3)) = N3.frac (298799889946949518812177098291941894161623569590231717062605073798910733) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298799889946949518812177098291941894161623569590231717062605073798910733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298799889946949518812177098291941894161623569590231717062605073798910733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082F02AtanDown ^ 2)) * q11EdgeS001G029082F02AtanH3)) = q11EdgeS001G029082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F02AtanDown ^ 2) 2 3 q11EdgeS001G029082F02AtanH3 q11EdgeS001G029082F02AtanH2 q11EdgeS001G029082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3c0bb9f0c3bfcae0 : q11EdgeS001G029082F02AtanH1 = N3.frac (37630461338980884622027666325620746907924515544673071828461013626946797426156832785947756801627) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G029082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F02AtanH1_exact : hsum (-q11EdgeS001G029082F02AtanDown ^ 2) 1 5 = q11EdgeS001G029082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G029082F02AtanDown = N3.frac (6836077621) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6836077621 : Int) * (6836077621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46731957240337019641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F02AtanDown ^ 2) = (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) := pow_two q11EdgeS001G029082F02AtanDown
  have hBridge8 : (q11EdgeS001G029082F02AtanDown ^ 2) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F02AtanDown ^ 2)) = N3.frac (-46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F02AtanH1 = N3.frac (37630461338980884622027666325620746907924515544673071828461013626946797426156832785947756801627) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3c0bb9f0c3bfcae0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F02AtanH2 = N3.frac (298799889946949518812177098291941894161623569590231717062605073798910733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_58a0159adb96ff27
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-46731957240337019641 : Int) * (298799889946949518812177098291941894161623569590231717062605073798910733 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-13963503680418252213209996184561508306620370273430083294861877122168993469629544321426706853 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F02AtanDown ^ 2)) * q11EdgeS001G029082F02AtanH2) = N3.frac (-13963503680418252213209996184561508306620370273430083294861877122168993469629544321426706853) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-13963503680418252213209996184561508306620370273430083294861877122168993469629544321426706853 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37630461338980884622027666325620746907924515544673071828461013626946797426156832785947756801627 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082F02AtanDown ^ 2)) * q11EdgeS001G029082F02AtanH2)) = N3.frac (37630461338980884622027666325620746907924515544673071828461013626946797426156832785947756801627) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37630461338980884622027666325620746907924515544673071828461013626946797426156832785947756801627 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37630461338980884622027666325620746907924515544673071828461013626946797426156832785947756801627 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082F02AtanDown ^ 2)) * q11EdgeS001G029082F02AtanH2)) = q11EdgeS001G029082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F02AtanDown ^ 2) 1 4 q11EdgeS001G029082F02AtanH2 q11EdgeS001G029082F02AtanH1 q11EdgeS001G029082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_122268c4df591607 : q11EdgeS001G029082F02AtanH0 = N3.frac (8531238421796451994359274523505484289816825916589366856144801237015012590946395520149520632079991774192913854511063933) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G029082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F02AtanH0_exact : hsum (-q11EdgeS001G029082F02AtanDown ^ 2) 0 6 = q11EdgeS001G029082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G029082F02AtanDown = N3.frac (6836077621) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6836077621 : Int) * (6836077621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46731957240337019641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F02AtanDown ^ 2) = (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) := pow_two q11EdgeS001G029082F02AtanDown
  have hBridge8 : (q11EdgeS001G029082F02AtanDown ^ 2) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F02AtanDown ^ 2)) = N3.frac (-46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F02AtanH0 = N3.frac (8531238421796451994359274523505484289816825916589366856144801237015012590946395520149520632079991774192913854511063933) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_122268c4df591607
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F02AtanH1 = N3.frac (37630461338980884622027666325620746907924515544673071828461013626946797426156832785947756801627) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3c0bb9f0c3bfcae0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-46731957240337019641 : Int) * (37630461338980884622027666325620746907924515544673071828461013626946797426156832785947756801627 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-1758545110227410049905098181867074845755119170806437882751053341951530193469152884881403743522769269271519639755907 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F02AtanDown ^ 2)) * q11EdgeS001G029082F02AtanH1) = N3.frac (-1758545110227410049905098181867074845755119170806437882751053341951530193469152884881403743522769269271519639755907) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-1758545110227410049905098181867074845755119170806437882751053341951530193469152884881403743522769269271519639755907 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8531238421796451994359274523505484289816825916589366856144801237015012590946395520149520632079991774192913854511063933 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082F02AtanDown ^ 2)) * q11EdgeS001G029082F02AtanH1)) = N3.frac (8531238421796451994359274523505484289816825916589366856144801237015012590946395520149520632079991774192913854511063933) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8531238421796451994359274523505484289816825916589366856144801237015012590946395520149520632079991774192913854511063933 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8531238421796451994359274523505484289816825916589366856144801237015012590946395520149520632079991774192913854511063933 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082F02AtanDown ^ 2)) * q11EdgeS001G029082F02AtanH1)) = q11EdgeS001G029082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F02AtanDown ^ 2) 0 5 q11EdgeS001G029082F02AtanH1 q11EdgeS001G029082F02AtanH0 q11EdgeS001G029082F02AtanH1_exact hBridge33
theorem q11EdgeS001G029082F02AtanP0_exact : (q11EdgeS001G029082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G029082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G029082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_96fc52d4346d17a1 : q11EdgeS001G029082F02AtanP1 = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G029082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F02AtanP1_exact : (q11EdgeS001G029082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G029082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G029082F02AtanP1 = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_96fc52d4346d17a1
  have hBridge2 : q11EdgeS001G029082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082F02AtanDown = N3.frac (6836077621) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6836077621 : Int) * (6836077621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46731957240337019641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F02AtanDown ^ 2) = (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) := pow_two q11EdgeS001G029082F02AtanDown
  have hBridge10 : (q11EdgeS001G029082F02AtanDown ^ 2) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (46731957240337019641 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46731957240337019641 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F02AtanP0 * (q11EdgeS001G029082F02AtanDown ^ 2)) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46731957240337019641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (46731957240337019641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F02AtanP0 * (q11EdgeS001G029082F02AtanDown ^ 2)) = q11EdgeS001G029082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F02AtanDown ^ 2) 0 q11EdgeS001G029082F02AtanP0 q11EdgeS001G029082F02AtanP1 q11EdgeS001G029082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8fb64707ca0e8bd9 : q11EdgeS001G029082F02AtanP2 = N3.frac (2183875827512687592504617883918419768881) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G029082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F02AtanP2_exact : (q11EdgeS001G029082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G029082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G029082F02AtanP2 = N3.frac (2183875827512687592504617883918419768881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8fb64707ca0e8bd9
  have hBridge2 : q11EdgeS001G029082F02AtanP1 = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_96fc52d4346d17a1
  have hBridge3 : q11EdgeS001G029082F02AtanDown = N3.frac (6836077621) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6836077621 : Int) * (6836077621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46731957240337019641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F02AtanDown ^ 2) = (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) := pow_two q11EdgeS001G029082F02AtanDown
  have hBridge10 : (q11EdgeS001G029082F02AtanDown ^ 2) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46731957240337019641 : Int) * (46731957240337019641 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (2183875827512687592504617883918419768881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F02AtanP1 * (q11EdgeS001G029082F02AtanDown ^ 2)) = N3.frac (2183875827512687592504617883918419768881) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2183875827512687592504617883918419768881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (2183875827512687592504617883918419768881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F02AtanP1 * (q11EdgeS001G029082F02AtanDown ^ 2)) = q11EdgeS001G029082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F02AtanDown ^ 2) 1 q11EdgeS001G029082F02AtanP1 q11EdgeS001G029082F02AtanP2 q11EdgeS001G029082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6dc62b41a283a08c : q11EdgeS001G029082F02AtanP3 = N3.frac (102056791789528541177781251349185936897797940152235577591721) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G029082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F02AtanP3_exact : (q11EdgeS001G029082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G029082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G029082F02AtanP3 = N3.frac (102056791789528541177781251349185936897797940152235577591721) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6dc62b41a283a08c
  have hBridge2 : q11EdgeS001G029082F02AtanP2 = N3.frac (2183875827512687592504617883918419768881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8fb64707ca0e8bd9
  have hBridge3 : q11EdgeS001G029082F02AtanDown = N3.frac (6836077621) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6836077621 : Int) * (6836077621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46731957240337019641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F02AtanDown ^ 2) = (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) := pow_two q11EdgeS001G029082F02AtanDown
  have hBridge10 : (q11EdgeS001G029082F02AtanDown ^ 2) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2183875827512687592504617883918419768881 : Int) * (46731957240337019641 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (102056791789528541177781251349185936897797940152235577591721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F02AtanP2 * (q11EdgeS001G029082F02AtanDown ^ 2)) = N3.frac (102056791789528541177781251349185936897797940152235577591721) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102056791789528541177781251349185936897797940152235577591721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (102056791789528541177781251349185936897797940152235577591721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F02AtanP2 * (q11EdgeS001G029082F02AtanDown ^ 2)) = q11EdgeS001G029082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F02AtanDown ^ 2) 2 q11EdgeS001G029082F02AtanP2 q11EdgeS001G029082F02AtanP3 q11EdgeS001G029082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_aa804396d3d54d46 : q11EdgeS001G029082F02AtanP4 = N3.frac (4769313629994226009410171332630839066423464999449896617903653869717429455992161) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G029082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F02AtanP4_exact : (q11EdgeS001G029082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G029082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G029082F02AtanP4 = N3.frac (4769313629994226009410171332630839066423464999449896617903653869717429455992161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_aa804396d3d54d46
  have hBridge2 : q11EdgeS001G029082F02AtanP3 = N3.frac (102056791789528541177781251349185936897797940152235577591721) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6dc62b41a283a08c
  have hBridge3 : q11EdgeS001G029082F02AtanDown = N3.frac (6836077621) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6836077621 : Int) * (6836077621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46731957240337019641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F02AtanDown ^ 2) = (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) := pow_two q11EdgeS001G029082F02AtanDown
  have hBridge10 : (q11EdgeS001G029082F02AtanDown ^ 2) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102056791789528541177781251349185936897797940152235577591721 : Int) * (46731957240337019641 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (4769313629994226009410171332630839066423464999449896617903653869717429455992161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F02AtanP3 * (q11EdgeS001G029082F02AtanDown ^ 2)) = N3.frac (4769313629994226009410171332630839066423464999449896617903653869717429455992161) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4769313629994226009410171332630839066423464999449896617903653869717429455992161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (4769313629994226009410171332630839066423464999449896617903653869717429455992161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F02AtanP3 * (q11EdgeS001G029082F02AtanDown ^ 2)) = q11EdgeS001G029082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F02AtanDown ^ 2) 3 q11EdgeS001G029082F02AtanP3 q11EdgeS001G029082F02AtanP4 q11EdgeS001G029082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3a9f23e74868c42d : q11EdgeS001G029082F02AtanP5 = N3.frac (222879360622646703686049025219342466521694623054624003598384840435048447819902558473896943399034201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G029082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F02AtanP5_exact : (q11EdgeS001G029082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G029082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G029082F02AtanP5 = N3.frac (222879360622646703686049025219342466521694623054624003598384840435048447819902558473896943399034201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3a9f23e74868c42d
  have hBridge2 : q11EdgeS001G029082F02AtanP4 = N3.frac (4769313629994226009410171332630839066423464999449896617903653869717429455992161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_aa804396d3d54d46
  have hBridge3 : q11EdgeS001G029082F02AtanDown = N3.frac (6836077621) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6836077621 : Int) * (6836077621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46731957240337019641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F02AtanDown ^ 2) = (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) := pow_two q11EdgeS001G029082F02AtanDown
  have hBridge10 : (q11EdgeS001G029082F02AtanDown ^ 2) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4769313629994226009410171332630839066423464999449896617903653869717429455992161 : Int) * (46731957240337019641 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (222879360622646703686049025219342466521694623054624003598384840435048447819902558473896943399034201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F02AtanP4 * (q11EdgeS001G029082F02AtanDown ^ 2)) = N3.frac (222879360622646703686049025219342466521694623054624003598384840435048447819902558473896943399034201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (222879360622646703686049025219342466521694623054624003598384840435048447819902558473896943399034201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (222879360622646703686049025219342466521694623054624003598384840435048447819902558473896943399034201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F02AtanP4 * (q11EdgeS001G029082F02AtanDown ^ 2)) = q11EdgeS001G029082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F02AtanDown ^ 2) 4 q11EdgeS001G029082F02AtanP4 q11EdgeS001G029082F02AtanP5 q11EdgeS001G029082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d7886b44a6fce188 : q11EdgeS001G029082F02AtanP6 = N3.frac (10415588750371180254386747359640099385595787401249803161010826201357617427951319895270622408002220794164905066167741841) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G029082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F02AtanP6_exact : (q11EdgeS001G029082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G029082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G029082F02AtanP6 = N3.frac (10415588750371180254386747359640099385595787401249803161010826201357617427951319895270622408002220794164905066167741841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d7886b44a6fce188
  have hBridge2 : q11EdgeS001G029082F02AtanP5 = N3.frac (222879360622646703686049025219342466521694623054624003598384840435048447819902558473896943399034201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3a9f23e74868c42d
  have hBridge3 : q11EdgeS001G029082F02AtanDown = N3.frac (6836077621) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6836077621 : Int) * (6836077621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46731957240337019641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F02AtanDown ^ 2) = (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanDown) := pow_two q11EdgeS001G029082F02AtanDown
  have hBridge10 : (q11EdgeS001G029082F02AtanDown ^ 2) = N3.frac (46731957240337019641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (222879360622646703686049025219342466521694623054624003598384840435048447819902558473896943399034201 : Int) * (46731957240337019641 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (10415588750371180254386747359640099385595787401249803161010826201357617427951319895270622408002220794164905066167741841 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F02AtanP5 * (q11EdgeS001G029082F02AtanDown ^ 2)) = N3.frac (10415588750371180254386747359640099385595787401249803161010826201357617427951319895270622408002220794164905066167741841) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10415588750371180254386747359640099385595787401249803161010826201357617427951319895270622408002220794164905066167741841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (10415588750371180254386747359640099385595787401249803161010826201357617427951319895270622408002220794164905066167741841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F02AtanP5 * (q11EdgeS001G029082F02AtanDown ^ 2)) = q11EdgeS001G029082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F02AtanDown ^ 2) 5 q11EdgeS001G029082F02AtanP5 q11EdgeS001G029082F02AtanP6 q11EdgeS001G029082F02AtanP5_exact hBridge19
def q11EdgeS001G029082F02AtanSeries : QI := ⟨((57285154324590743220765779676046399844742428366239983359613722584880457179496529766109398917332932475857969737198397515822325350556193073695348586885459 : Rat) / (45045 * 2 ^ 494)), ((57285154326686132042756527156713280304834565270017629463138902453703273305770524456351132773369028484987022394566058406433388465098703757961811707383469 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G029082F02AtanShifted : QI := ⟨((57285154324590743220765779676046399844742428366239983359613722584880457179496529766109398917332932475857969737198397515822325350556193073695348586885459 : Rat) / (45045 * 2 ^ 494)), ((57285154326686132042756527156713280304834565270017629463138902453703273305770524456351132773369028484987022394566058406433388465098703757961811707383469 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G029082F02AtanPositive : QI := ⟨((67933642836718874230680843752808670589263712156426351455818692895677436009132177520060416155905501750656246789314241172698305634507836077678645184789182968567266821063 : Rat) / (859165191650390625 * 2 ^ 494)), ((67933642836758840600948907667115456918449560813113421995318096347485146388283554589579853320296051699827743382257799883748284514425502513154621829638191194261695478841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G029082F02AtanValue : QI := ⟨((1699770151017 : Rat) / 1099511627776), ((1699770151019 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_be09d8597c0aff59 : q11EdgeS001G029082F02AtanSeries.lo = N3.frac (57285154324590743220765779676046399844742428366239983359613722584880457179496529766109398917332932475857969737198397515822325350556193073695348586885459) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G029082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4462fcfa91c43511 : q11EdgeS001G029082F02AtanSeries.hi = N3.frac (57285154326686132042756527156713280304834565270017629463138902453703273305770524456351132773369028484987022394566058406433388465098703757961811707383469) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G029082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F02AtanSeries_exact : atser q11EdgeS001G029082F02AtanRatio = q11EdgeS001G029082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G029082F02AtanRatio q11EdgeS001G029082F02AtanDown q11EdgeS001G029082F02AtanUp q11EdgeS001G029082F02AtanH0 q11EdgeS001G029082F02AtanP6 q11EdgeS001G029082F02AtanSeries
    q11EdgeS001G029082F02AtanDown_exact q11EdgeS001G029082F02AtanUp_exact q11EdgeS001G029082F02AtanH0_exact q11EdgeS001G029082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F02AtanDown = N3.frac (6836077621) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G029082F02AtanUp = N3.frac (27344310485) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G029082F02AtanH0 = N3.frac (8531238421796451994359274523505484289816825916589366856144801237015012590946395520149520632079991774192913854511063933) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_122268c4df591607
  have hBridge7 : q11EdgeS001G029082F02AtanP6 = N3.frac (10415588750371180254386747359640099385595787401249803161010826201357617427951319895270622408002220794164905066167741841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d7886b44a6fce188
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (6836077621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6836077621 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G029082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6836077621 : Int) * (8531238421796451994359274523505484289816825916589366856144801237015012590946395520149520632079991774192913854511063933 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (58320208054658084095840254803931279624383881837649383411850602071851444414001881625908792566839806449424263737603934049281543393 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanH0) = N3.frac (58320208054658084095840254803931279624383881837649383411850602071851444414001881625908792566839806449424263737603934049281543393) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6836077621 : Int) * (10415588750371180254386747359640099385595787401249803161010826201357617427951319895270622408002220794164905066167741841 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (71201773165951780780370330704216522024087212005557526819641168733821248317097597813471565582085112889291554906418824231365440261 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanP6) = N3.frac (71201773165951780780370330704216522024087212005557526819641168733821248317097597813471565582085112889291554906418824231365440261) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (71201773165951780780370330704216522024087212005557526819641168733821248317097597813471565582085112889291554906418824231365440261 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (71201773165951780780370330704216522024087212005557526819641168733821248317097597813471565582085112889291554906418824231365440261 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanP6) / (13 : Rat)) = N3.frac (71201773165951780780370330704216522024087212005557526819641168733821248317097597813471565582085112889291554906418824231365440261) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((58320208054658084095840254803931279624383881837649383411850602071851444414001881625908792566839806449424263737603934049281543393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (71201773165951780780370330704216522024087212005557526819641168733821248317097597813471565582085112889291554906418824231365440261 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (57285154324590743220765779676046399844742428366239983359613722584880457179496529766109398917332932475857969737198397515822325350556193073695348586885459 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanH0) - ((q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanP6) / (13 : Rat))) = N3.frac (57285154324590743220765779676046399844742428366239983359613722584880457179496529766109398917332932475857969737198397515822325350556193073695348586885459) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((58320208054658084095840254803931279624383881837649383411850602071851444414001881625908792566839806449424263737603934049281543393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (71201773165951780780370330704216522024087212005557526819641168733821248317097597813471565582085112889291554906418824231365440261 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (57285154324590743221259207964086445685550394758020203857240646964078970840356643065434780168170418828705327686682247348145115826057675525618711087894189 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanH0) + ((q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanP6) / (13 : Rat))) = N3.frac (57285154324590743221259207964086445685550394758020203857240646964078970840356643065434780168170418828705327686682247348145115826057675525618711087894189) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27344310485 : Int) * 274877906944 - (6836077621 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G029082F02AtanUp - q11EdgeS001G029082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((57285154324590743221259207964086445685550394758020203857240646964078970840356643065434780168170418828705327686682247348145115826057675525618711087894189 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (57285154326686132042756527156713280304834565270017629463138902453703273305770524456351132773369028484987022394566058406433388465098703757961811707383469 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanH0) + ((q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G029082F02AtanUp - q11EdgeS001G029082F02AtanDown)) = N3.frac (57285154326686132042756527156713280304834565270017629463138902453703273305770524456351132773369028484987022394566058406433388465098703757961811707383469) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G029082F02AtanSeries.lo = N3.frac (57285154324590743220765779676046399844742428366239983359613722584880457179496529766109398917332932475857969737198397515822325350556193073695348586885459) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_be09d8597c0aff59
  have hBridge52 : q11EdgeS001G029082F02AtanSeries.hi = N3.frac (57285154326686132042756527156713280304834565270017629463138902453703273305770524456351132773369028484987022394566058406433388465098703757961811707383469) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4462fcfa91c43511
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (57285154324590743220765779676046399844742428366239983359613722584880457179496529766109398917332932475857969737198397515822325350556193073695348586885459 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (57285154324590743220765779676046399844742428366239983359613722584880457179496529766109398917332932475857969737198397515822325350556193073695348586885459 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanH0) - ((q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanP6) / (13 : Rat))) = q11EdgeS001G029082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (57285154326686132042756527156713280304834565270017629463138902453703273305770524456351132773369028484987022394566058406433388465098703757961811707383469 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (57285154326686132042756527156713280304834565270017629463138902453703273305770524456351132773369028484987022394566058406433388465098703757961811707383469 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanH0) + ((q11EdgeS001G029082F02AtanDown * q11EdgeS001G029082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G029082F02AtanUp - q11EdgeS001G029082F02AtanDown)) = q11EdgeS001G029082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dc4fa7948234f836 : q11EdgeS001G029082F02AtanShifted.lo = N3.frac (57285154324590743220765779676046399844742428366239983359613722584880457179496529766109398917332932475857969737198397515822325350556193073695348586885459) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G029082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_110cdbf7cd99633d : q11EdgeS001G029082F02AtanShifted.hi = N3.frac (57285154326686132042756527156713280304834565270017629463138902453703273305770524456351132773369028484987022394566058406433388465098703757961811707383469) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G029082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F02AtanShifted_exact : atanS q11EdgeS001G029082F02AtanReduced = q11EdgeS001G029082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G029082F02AtanReduced q11EdgeS001G029082F02AtanRatio q11EdgeS001G029082F02AtanIndex q11EdgeS001G029082F02AtanSeries q11EdgeS001G029082F02AtanShifted
    q11EdgeS001G029082F02AtanIndex_exact q11EdgeS001G029082F02AtanRatio_exact q11EdgeS001G029082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F02AtanSeries.lo = N3.frac (57285154324590743220765779676046399844742428366239983359613722584880457179496529766109398917332932475857969737198397515822325350556193073695348586885459) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_be09d8597c0aff59
  have hBridge5 : q11EdgeS001G029082F02AtanSeries.hi = N3.frac (57285154326686132042756527156713280304834565270017629463138902453703273305770524456351132773369028484987022394566058406433388465098703757961811707383469) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4462fcfa91c43511
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (57285154324590743220765779676046399844742428366239983359613722584880457179496529766109398917332932475857969737198397515822325350556193073695348586885459 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (57285154324590743220765779676046399844742428366239983359613722584880457179496529766109398917332932475857969737198397515822325350556193073695348586885459 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G029082F02AtanSeries.lo) = N3.frac (57285154324590743220765779676046399844742428366239983359613722584880457179496529766109398917332932475857969737198397515822325350556193073695348586885459) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (57285154326686132042756527156713280304834565270017629463138902453703273305770524456351132773369028484987022394566058406433388465098703757961811707383469 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (57285154326686132042756527156713280304834565270017629463138902453703273305770524456351132773369028484987022394566058406433388465098703757961811707383469 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G029082F02AtanSeries.hi) = N3.frac (57285154326686132042756527156713280304834565270017629463138902453703273305770524456351132773369028484987022394566058406433388465098703757961811707383469) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G029082F02AtanShifted.lo = N3.frac (57285154324590743220765779676046399844742428366239983359613722584880457179496529766109398917332932475857969737198397515822325350556193073695348586885459) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc4fa7948234f836
  have hBridge17 : q11EdgeS001G029082F02AtanShifted.hi = N3.frac (57285154326686132042756527156713280304834565270017629463138902453703273305770524456351132773369028484987022394566058406433388465098703757961811707383469) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_110cdbf7cd99633d
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (57285154324590743220765779676046399844742428366239983359613722584880457179496529766109398917332932475857969737198397515822325350556193073695348586885459 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (57285154324590743220765779676046399844742428366239983359613722584880457179496529766109398917332932475857969737198397515822325350556193073695348586885459 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G029082F02AtanSeries.lo) = q11EdgeS001G029082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (57285154326686132042756527156713280304834565270017629463138902453703273305770524456351132773369028484987022394566058406433388465098703757961811707383469 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (57285154326686132042756527156713280304834565270017629463138902453703273305770524456351132773369028484987022394566058406433388465098703757961811707383469 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G029082F02AtanSeries.hi) = q11EdgeS001G029082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G029082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0c22cc0bfad1916e : q11EdgeS001G029082F02AtanPositive.lo = N3.frac (67933642836718874230680843752808670589263712156426351455818692895677436009132177520060416155905501750656246789314241172698305634507836077678645184789182968567266821063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G029082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d3925991df2c3d5 : q11EdgeS001G029082F02AtanPositive.hi = N3.frac (67933642836758840600948907667115456918449560813113421995318096347485146388283554589579853320296051699827743382257799883748284514425502513154621829638191194261695478841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G029082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F02AtanPositive_exact : atanP q11EdgeS001G029082F02AtanMagnitude = q11EdgeS001G029082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G029082F02AtanMagnitude q11EdgeS001G029082F02AtanReduced q11EdgeS001G029082F02AtanShifted q11EdgeS001G029082F02AtanPositive
    q11EdgeS001G029082F02AtanReduced_exact q11EdgeS001G029082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F02AtanMagnitude = N3.frac (61413620666788724989) (1527326377500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt7 : (1 : Int) * 1527326377500000000 < (61413620666788724989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59886294289288724988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G029082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G029082F02AtanShifted.lo = N3.frac (57285154324590743220765779676046399844742428366239983359613722584880457179496529766109398917332932475857969737198397515822325350556193073695348586885459) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc4fa7948234f836
  have hBridge24 : q11EdgeS001G029082F02AtanShifted.hi = N3.frac (57285154326686132042756527156713280304834565270017629463138902453703273305770524456351132773369028484987022394566058406433388465098703757961811707383469) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_110cdbf7cd99633d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (57285154326686132042756527156713280304834565270017629463138902453703273305770524456351132773369028484987022394566058406433388465098703757961811707383469 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67933642836718874230680843752808670589263712156426351455818692895677436009132177520060416155905501750656246789314241172698305634507836077678645184789182968567266821063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082F02AtanShifted.hi) = N3.frac (67933642836718874230680843752808670589263712156426351455818692895677436009132177520060416155905501750656246789314241172698305634507836077678645184789182968567266821063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (57285154324590743220765779676046399844742428366239983359613722584880457179496529766109398917332932475857969737198397515822325350556193073695348586885459 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67933642836758840600948907667115456918449560813113421995318096347485146388283554589579853320296051699827743382257799883748284514425502513154621829638191194261695478841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082F02AtanShifted.lo) = N3.frac (67933642836758840600948907667115456918449560813113421995318096347485146388283554589579853320296051699827743382257799883748284514425502513154621829638191194261695478841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G029082F02AtanPositive.lo = N3.frac (67933642836718874230680843752808670589263712156426351455818692895677436009132177520060416155905501750656246789314241172698305634507836077678645184789182968567266821063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0c22cc0bfad1916e
  have hBridge46 : q11EdgeS001G029082F02AtanPositive.hi = N3.frac (67933642836758840600948907667115456918449560813113421995318096347485146388283554589579853320296051699827743382257799883748284514425502513154621829638191194261695478841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8d3925991df2c3d5
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67933642836718874230680843752808670589263712156426351455818692895677436009132177520060416155905501750656246789314241172698305634507836077678645184789182968567266821063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67933642836718874230680843752808670589263712156426351455818692895677436009132177520060416155905501750656246789314241172698305634507836077678645184789182968567266821063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082F02AtanShifted.hi) = q11EdgeS001G029082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67933642836758840600948907667115456918449560813113421995318096347485146388283554589579853320296051699827743382257799883748284514425502513154621829638191194261695478841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67933642836758840600948907667115456918449560813113421995318096347485146388283554589579853320296051699827743382257799883748284514425502513154621829638191194261695478841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082F02AtanShifted.lo) = q11EdgeS001G029082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G029082F02AtanValue_exact : atanI q11EdgeS001G029082F02AtanArgument = q11EdgeS001G029082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G029082F02AtanArgument q11EdgeS001G029082F02AtanMagnitude q11EdgeS001G029082F02AtanPositive q11EdgeS001G029082F02AtanValue
    q11EdgeS001G029082F02AtanMagnitude_exact q11EdgeS001G029082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F02AtanArgument = N3.frac (61413620666788724989) (1527326377500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt7 : (0 : Int) * 1527326377500000000 ≤ (61413620666788724989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61413620666788724989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G029082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082F02AtanPositive.lo = N3.frac (67933642836718874230680843752808670589263712156426351455818692895677436009132177520060416155905501750656246789314241172698305634507836077678645184789182968567266821063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0c22cc0bfad1916e
  have hBridge10 : q11EdgeS001G029082F02AtanPositive.hi = N3.frac (67933642836758840600948907667115456918449560813113421995318096347485146388283554589579853320296051699827743382257799883748284514425502513154621829638191194261695478841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8d3925991df2c3d5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1699770151017 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67933642836718874230680843752808670589263712156426351455818692895677436009132177520060416155905501750656246789314241172698305634507836077678645184789182968567266821063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40571778441991992375603719830440078558005783088903390160320007547375929481891557007534459399983776534557400232408916200086199904835912894824705371291384978296052645888 rfl
  have hInt13 : (67933642836718874230680843752808670589263712156426351455818692895677436009132177520060416155905501750656246789314241172698305634507836077678645184789182968567266821063 : Int) * 1099511627776 < ((1699770151017 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3371710135815467018953794924570289017758467953703992805445844092100592385338549979440286978920909665722101052704759215015504490312068608807119934308615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G029082F02AtanPositive.lo) = N3.frac (1699770151017) 1099511627776 := root129_rdn_cert (1699770151017 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1699770151019 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67933642836758840600948907667115456918449560813113421995318096347485146388283554589579853320296051699827743382257799883748284514425502513154621829638191194261695478841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40571778693921816868507016521985944320225448384219600672602964636200142833938520710962990626465371823688212628081957133679154839278685512484960038186226466087675887615 rfl
  have hInt17 : (67933642836758840600948907667115456918449560813113421995318096347485146388283554589579853320296051699827743382257799883748284514425502513154621829638191194261695478841 : Int) * 1099511627776 ≤ (1699770151019 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3371709883885642526050498233024423255538802658387782293162887003276379033291586276011755752439314376591288657031718281422549555869295991146865267413773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G029082F02AtanPositive.hi) = N3.frac (1699770151019) 1099511627776 := root129_rup_cert (1699770151019 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G029082F02AtanValue.lo = N3.frac (1699770151017) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G029082F02AtanValue.hi = N3.frac (1699770151019) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1699770151017 : Int) * 1099511627776 = (1699770151017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G029082F02AtanPositive.lo) = q11EdgeS001G029082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1699770151019 : Int) * 1099511627776 = (1699770151019 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G029082F02AtanPositive.hi) = q11EdgeS001G029082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G029082F02 : EV := ⟨⟨((3381833003261 : Rat) / 1099511627776), ((1690916501689 : Rat) / 549755813888)⟩, ⟨((1747530018729 : Rat) / 1099511627776), ((3495060037505 : Rat) / 2199023255552)⟩, ⟨((1699770151017 : Rat) / 1099511627776), ((1699770151019 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G029082F02AtU_exact : edge q11EdgeS001G029082F02U q11EdgeS001G029082Y = q11EdgeS001G029082F02 := by
  refine q11Edge082_exact q11EdgeS001G029082F02U q11EdgeS001G029082Y q11EdgeS001G029082F02LogArgument q11EdgeS001G029082F02AtanArgument q11EdgeS001G029082F02LogValue q11EdgeS001G029082F02AtanValue q11EdgeS001G029082F02
    q11EdgeS001G029082F02LogArgument_exact q11EdgeS001G029082F02AtanArgument_exact q11EdgeS001G029082F02LogValue_exact q11EdgeS001G029082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F02U = N3.frac (61413620666788724989) (12535586291083805000) := rfl
  have hBridge5 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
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
  have hInt17 : 0 < (12535586291083805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12535586291083804999 rfl
  have hInt18 : (0 : Int) * 12535586291083805000 ≤ (61413620666788724989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61413620666788724989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G029082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2507117258216761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2507117258216760 rfl
  have hInt22 : (0 : Int) * 2507117258216761 ≤ (305465275500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305465275500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G029082F02LogValue.lo = N3.frac (1747530018729) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G029082F02LogValue.hi = N3.frac (3495060037505) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1747530018729 : Int) * (1099511627776 : Int) = (1747530018729 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F02LogValue.lo) = N3.frac (1747530018729) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3495060037505 : Int) * (2199023255552 : Int) = (3495060037505 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F02LogValue.hi) = N3.frac (3495060037505) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G029082F02AtanValue.lo = N3.frac (1699770151017) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G029082F02AtanValue.hi = N3.frac (1699770151019) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1747530018729 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (648018390953 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F02LogValue.lo) - (1 : Rat)) = N3.frac (648018390953) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13783022888036064990781767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (61413620666788724989 : Int) * (648018390953 : Int) * (13783022888036064990781767680000 : Int) = (39797155647090336532974202624517 : Int) * 12535586291083805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F02LogValue.lo) - (1 : Rat))) = N3.frac (39797155647090336532974202624517) (13783022888036064990781767680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (305465275500000 : Int) * (1699770151017 : Int) * (86143893050225406192386048 : Int) = (16225648670846390943234375 : Int) * 2507117258216761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G029082Y * q11EdgeS001G029082F02AtanValue.lo) = N3.frac (16225648670846390943234375) (86143893050225406192386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13783022888036064990781767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13783022888036064990781767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((39797155647090336532974202624517 : Int) * 86143893050225406192386048 + (16225648670846390943234375 : Int) * 13783022888036064990781767680000) * (13783022888036064990781767680000 : Int) = (42393259434425759083891702624517 : Int) * 13783022888036064990781767680000 * 86143893050225406192386048 := rfl
  have hBridge57 : ((q11EdgeS001G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F02AtanValue.lo)) = N3.frac (42393259434425759083891702624517) (13783022888036064990781767680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3495060037505 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1296036781953 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F02LogValue.hi) - (1 : Rat)) = N3.frac (1296036781953) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (61413620666788724989 : Int) * (1296036781953 : Int) * (27566045776072129981563535360000 : Int) = (79594311297067113237287475323517 : Int) * 12535586291083805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F02LogValue.hi) - (1 : Rat))) = N3.frac (79594311297067113237287475323517) (27566045776072129981563535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (305465275500000 : Int) * (1699770151019 : Int) * (86143893050225406192386048 : Int) = (16225648670865482522953125 : Int) * 2507117258216761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G029082Y * q11EdgeS001G029082F02AtanValue.hi) = N3.frac (16225648670865482522953125) (86143893050225406192386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((79594311297067113237287475323517 : Int) * 86143893050225406192386048 + (16225648670865482522953125 : Int) * 27566045776072129981563535360000) * (27566045776072129981563535360000 : Int) = (84786518871744067644632475323517 : Int) * 27566045776072129981563535360000 * 86143893050225406192386048 := rfl
  have hBridge77 : ((q11EdgeS001G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F02AtanValue.hi)) = N3.frac (84786518871744067644632475323517) (27566045776072129981563535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13783022888036064990781767680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3381833003261 : Int) * 13783022888036064990781767680000 ≤ (42393259434425759083891702624517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13628088298098820086033591304192 rfl
  have hInt80 : (42393259434425759083891702624517 : Int) * 1099511627776 < ((3381833003261 : Int)+1) * 13783022888036064990781767680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154934589937244904748176375807 rfl
  have hBridge81 : (rdn ((q11EdgeS001G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F02AtanValue.lo))) = N3.frac (3381833003261) 1099511627776 := root129_rdn_cert (3381833003261 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27566045776072129981563535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3381833003378 : Int)-1) * 27566045776072129981563535360000 < (84786518871744067644632475323517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9986650284768827377389972488191 rfl
  have hInt84 : (84786518871744067644632475323517 : Int) * 1099511627776 ≤ (3381833003378 : Int) * 27566045776072129981563535360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17579395491303302604173562871808 rfl
  have hBridge85 : (rup ((q11EdgeS001G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F02AtanValue.hi))) = N3.frac (3381833003378) 1099511627776 := root129_rup_cert (3381833003378 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G029082F02.g.lo = N3.frac (3381833003261) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3381833003261 : Int) * 1099511627776 = (3381833003261 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F02AtanValue.lo))) = q11EdgeS001G029082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G029082F02.g.hi = N3.frac (1690916501689) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3381833003378 : Int) * 549755813888 = (1690916501689 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F02AtanValue.hi))) = q11EdgeS001G029082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G029082F02.l.lo = N3.frac (1747530018729) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1747530018729 : Int) * 1099511627776 = (1747530018729 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F02LogValue.lo) = q11EdgeS001G029082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G029082F02.l.hi = N3.frac (3495060037505) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3495060037505 : Int) * 2199023255552 = (3495060037505 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F02LogValue.hi) = q11EdgeS001G029082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G029082F02.a.lo = N3.frac (1699770151017) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1699770151017 : Int) * 1099511627776 = (1699770151017 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G029082F02AtanValue.lo = q11EdgeS001G029082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G029082F02.a.hi = N3.frac (1699770151019) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1699770151019 : Int) * 1099511627776 = (1699770151019 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G029082F02AtanValue.hi = q11EdgeS001G029082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G029082F02_exact : edge (q11EdgeS001G029082X + frequencyEdge 2) q11EdgeS001G029082Y = q11EdgeS001G029082F02 := by
  rw [q11EdgeS001G029082F02U_exact]
  exact q11EdgeS001G029082F02AtU_exact

end Li2Lean.P0.Q11Data
end
