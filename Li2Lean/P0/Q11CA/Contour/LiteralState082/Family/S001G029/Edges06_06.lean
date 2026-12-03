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
def q11EdgeS001G029082P06U : Rat := ((17539068647995407489 : Rat) / 12535586291083805000)
def q11EdgeS001G029082P06LogArgument : Rat := ((309951654902502723678858630835157285121 : Rat) / 157140923661208226299241533278025000000)
def q11EdgeS001G029082P06AtanArgument : Rat := ((5846356215998469163 : Rat) / 509108792500000000)
theorem q11EdgeS001G029082P06U_exact : q11EdgeS001G029082X - pinnedEdge 6 = q11EdgeS001G029082P06U := by
  have hBridge1 : q11EdgeS001G029082X = N3.frac (30074654939079212489) (12535586291083805000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30074654939079212489 : Int) * 32 - (32 : Int) * 12535586291083805000) * (12535586291083805000 : Int) = (17539068647995407489 : Int) * 12535586291083805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G029082X - pinnedEdge 6) = N3.frac (17539068647995407489) (12535586291083805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G029082P06U = N3.frac (17539068647995407489) (12535586291083805000) := rfl
  have hInt9 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17539068647995407489 : Int) * 12535586291083805000 = (17539068647995407489 : Int) * 12535586291083805000 := rfl
  have hBridge12 : (q11EdgeS001G029082X - pinnedEdge 6) = q11EdgeS001G029082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G029082P06LogArgument_exact : q11EdgeS001G029082P06U ^ 2 + q11EdgeS001G029082Y ^ 2 = q11EdgeS001G029082P06LogArgument := by
  have hBridge1 : q11EdgeS001G029082P06U = N3.frac (17539068647995407489) (12535586291083805000) := rfl
  have hInt2 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17539068647995407489 : Int) * (17539068647995407489 : Int) * (157140923661208226299241533278025000000 : Int) = (307618929039095451172608630835157285121 : Int) * 12535586291083805000 * 12535586291083805000 := rfl
  have hBridge6 : (q11EdgeS001G029082P06U * q11EdgeS001G029082P06U) = N3.frac (307618929039095451172608630835157285121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P06U ^ 2) = (q11EdgeS001G029082P06U * q11EdgeS001G029082P06U) := pow_two q11EdgeS001G029082P06U
  have hBridge8 : (q11EdgeS001G029082P06U ^ 2) = N3.frac (307618929039095451172608630835157285121) (157140923661208226299241533278025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((307618929039095451172608630835157285121 : Int) * 6285636946448329051969661331121 + (93309034536290900250000000000 : Int) * 157140923661208226299241533278025000000) * (157140923661208226299241533278025000000 : Int) = (309951654902502723678858630835157285121 : Int) * 157140923661208226299241533278025000000 * 6285636946448329051969661331121 := rfl
  have hBridge21 : ((q11EdgeS001G029082P06U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = N3.frac (309951654902502723678858630835157285121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G029082P06LogArgument = N3.frac (309951654902502723678858630835157285121) (157140923661208226299241533278025000000) := rfl
  have hInt23 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (309951654902502723678858630835157285121 : Int) * 157140923661208226299241533278025000000 = (309951654902502723678858630835157285121 : Int) * 157140923661208226299241533278025000000 := rfl
  have hBridge26 : ((q11EdgeS001G029082P06U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = q11EdgeS001G029082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G029082P06AtanArgument_exact : q11EdgeS001G029082P06U / q11EdgeS001G029082Y = q11EdgeS001G029082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G029082P06U = N3.frac (17539068647995407489) (12535586291083805000) := rfl
  have hBridge2 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (509108792500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305465275500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17539068647995407489 : Int) * 2507117258216761 * (509108792500000000 : Int) = (5846356215998469163 : Int) * 12535586291083805000 * (305465275500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G029082P06U / q11EdgeS001G029082Y) = N3.frac (5846356215998469163) (509108792500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G029082P06AtanArgument = N3.frac (5846356215998469163) (509108792500000000) := rfl
  have hInt10 : (509108792500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (509108792500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5846356215998469163 : Int) * 509108792500000000 = (5846356215998469163 : Int) * 509108792500000000 := rfl
  have hBridge13 : (q11EdgeS001G029082P06U / q11EdgeS001G029082Y) = q11EdgeS001G029082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G029082P06LogK : Int := 1
def q11EdgeS001G029082P06LogDown : Rat := ((135545312081 : Rat) / 137438953472)
def q11EdgeS001G029082P06LogUp : Rat := ((1084362496649 : Rat) / 1099511627776)
def q11EdgeS001G029082P06LogY : Rat := ((-1893641391 : Rat) / 272984265553)
theorem q11EdgeS001G029082P06LogK_exact : logRed q11EdgeS001G029082P06LogArgument = q11EdgeS001G029082P06LogK := by
  have hBridge1 : q11EdgeS001G029082P06LogArgument = N3.frac (309951654902502723678858630835157285121) (157140923661208226299241533278025000000) := rfl
  have hInt2 : (157140923661208226299241533278025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-60699594191737134674716797190549438719 : Int) * 309951654902502723678858630835157285121 + (119726543750001337818389218815028408096 : Int) * 157140923661208226299241533278025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G029082P06LogArgument.num = (309951654902502723678858630835157285121 : Int) ∧ q11EdgeS001G029082P06LogArgument.den = (157140923661208226299241533278025000000 : Nat) := N3.canonical hInt2 (-60699594191737134674716797190549438719) (119726543750001337818389218815028408096) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 309951654902502723678858630835157285121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (309951654902502723678858630835157285121 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 309951654902502723678858630835157285121 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 157140923661208226299241533278025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (157140923661208226299241533278025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 157140923661208226299241533278025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (314281847322416452598483066556050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (309951654902502723678858630835157285121 : Int) * 1 * (314281847322416452598483066556050000000 : Int) = (309951654902502723678858630835157285121 : Int) * 157140923661208226299241533278025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G029082P06LogArgument / pow2z (1 : Int)) = N3.frac (309951654902502723678858630835157285121) (314281847322416452598483066556050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (314281847322416452598483066556050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314281847322416452598483066556049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (309951654902502723678858630835157285121 : Int) * 3 ≤ (4 : Int) * 314281847322416452598483066556050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327272424582157639357356373718728144637 rfl
  have hBridge42 : (q11EdgeS001G029082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (314281847322416452598483066556050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314281847322416452598483066556049999999 rfl
  have hInt45 : (2 : Int) * 314281847322416452598483066556050000000 ≤ (309951654902502723678858630835157285121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 301291270062675265839609759393371855363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G029082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 126 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G029082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G029082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 309951654902502723678858630835157285121 : Int) - (Nat.log2 157140923661208226299241533278025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G029082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G029082P06LogDown_exact : rdn (q11EdgeS001G029082P06LogArgument / pow2z q11EdgeS001G029082P06LogK) = q11EdgeS001G029082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G029082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G029082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P06LogArgument = N3.frac (309951654902502723678858630835157285121) (157140923661208226299241533278025000000) := rfl
  have hInt10 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (314281847322416452598483066556050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309951654902502723678858630835157285121 : Int) * 1 * (314281847322416452598483066556050000000 : Int) = (309951654902502723678858630835157285121 : Int) * 157140923661208226299241533278025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P06LogArgument / pow2z q11EdgeS001G029082P06LogK) = N3.frac (309951654902502723678858630835157285121) (314281847322416452598483066556050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (314281847322416452598483066556050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1084362496648 : Int) * 314281847322416452598483066556050000000 ≤ (309951654902502723678858630835157285121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34721932332747119080923863255255120896 rfl
  have hInt18 : (309951654902502723678858630835157285121 : Int) * 1099511627776 < ((1084362496648 : Int)+1) * 314281847322416452598483066556050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279559914989669333517559203300794879103 rfl
  have hBridge19 : (rdn (q11EdgeS001G029082P06LogArgument / pow2z q11EdgeS001G029082P06LogK)) = N3.frac (1084362496648) 1099511627776 := root129_rdn_cert (1084362496648 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082P06LogDown = N3.frac (135545312081) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084362496648 : Int) * 137438953472 = (135545312081 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G029082P06LogArgument / pow2z q11EdgeS001G029082P06LogK)) = q11EdgeS001G029082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082P06LogUp_exact : rup (q11EdgeS001G029082P06LogArgument / pow2z q11EdgeS001G029082P06LogK) = q11EdgeS001G029082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G029082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G029082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P06LogArgument = N3.frac (309951654902502723678858630835157285121) (157140923661208226299241533278025000000) := rfl
  have hInt10 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (314281847322416452598483066556050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309951654902502723678858630835157285121 : Int) * 1 * (314281847322416452598483066556050000000 : Int) = (309951654902502723678858630835157285121 : Int) * 157140923661208226299241533278025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P06LogArgument / pow2z q11EdgeS001G029082P06LogK) = N3.frac (309951654902502723678858630835157285121) (314281847322416452598483066556050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (314281847322416452598483066556050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1084362496649 : Int)-1) * 314281847322416452598483066556050000000 < (309951654902502723678858630835157285121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34721932332747119080923863255255120895 rfl
  have hInt18 : (309951654902502723678858630835157285121 : Int) * 1099511627776 ≤ (1084362496649 : Int) * 314281847322416452598483066556050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 279559914989669333517559203300794879104 rfl
  have hBridge19 : (rup (q11EdgeS001G029082P06LogArgument / pow2z q11EdgeS001G029082P06LogK)) = N3.frac (1084362496649) 1099511627776 := root129_rup_cert (1084362496649 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082P06LogUp = N3.frac (1084362496649) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084362496649 : Int) * 1099511627776 = (1084362496649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G029082P06LogArgument / pow2z q11EdgeS001G029082P06LogK)) = q11EdgeS001G029082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082P06LogY_exact : logCoordinate q11EdgeS001G029082P06LogDown = q11EdgeS001G029082P06LogY := by
  have hBridge1 : q11EdgeS001G029082P06LogDown = N3.frac (135545312081) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((135545312081 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-1893641391 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G029082P06LogDown - (1 : Rat)) = N3.frac (-1893641391) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((135545312081 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (272984265553 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G029082P06LogDown + (1 : Rat)) = N3.frac (272984265553) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-1893641391 : Int) * 137438953472 * (272984265553 : Int) = (-1893641391 : Int) * 137438953472 * (272984265553 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G029082P06LogDown - (1 : Rat)) / (q11EdgeS001G029082P06LogDown + (1 : Rat))) = N3.frac (-1893641391) (272984265553) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G029082P06LogDown = ((q11EdgeS001G029082P06LogDown - (1 : Rat)) / (q11EdgeS001G029082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G029082P06LogDown = N3.frac (-1893641391) (272984265553) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G029082P06LogY = N3.frac (-1893641391) (272984265553) := rfl
  have hInt23 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-1893641391 : Int) * 272984265553 = (-1893641391 : Int) * 272984265553 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G029082P06LogDown = q11EdgeS001G029082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G029082P06LogH0 : Rat := ((884797428481563257062717461090532134250997955488419195361505866220408073482231674918830025830139596685480589653047948 : Rat) / 884783236324320998181212309277241859099621781355811164668631508311148207479161119928245843271905063732080369803048865)
def q11EdgeS001G029082P06LogH1 : Rat := ((11873375245485363215428514430104836091518314746479857883181032658841056084789790228177764029729 : Rat) / 35619097319256577115835990957508454284510443864236593690728902093483271015542443773810635261955)
def q11EdgeS001G029082P06LogH2 : Rat := ((31866278417502419411603097996112483235116065278480500354034802384730208 : Rat) / 159325915690987569268863892682981061123042862380271888088993605527149665)
def q11EdgeS001G029082P06LogH3 : Rat := ((61088491640228335630138291203740348829613873655 : Rat) / 427603437278261085925893592588864677592878865037)
def q11EdgeS001G029082P06LogH4 : Rat := ((819756774534078422087828 : Rat) / 7377520514711571417185091)
def q11EdgeS001G029082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082P06LogP1 : Rat := ((3585877717708414881 : Rat) / 74520409239510822395809)
def q11EdgeS001G029082P06LogP2 : Rat := ((12858519006357710361840064997622244161 : Rat) / 5553291393224169947089527176478762046660764481)
def q11EdgeS001G029082P06LogP3 : Rat := ((46109076787628261129387431822220659906786087817267759841 : Rat) / 413833547249318361737308812163587171748163278909797111919463910460129)
def q11EdgeS001G029082P06LogP4 : Rat := ((165341511036862479008855182511369692934013591333152965329874652829898593921 : Rat) / 30839045298057642524533325504336324055853198150854193671626755059292875338131985951351199361)
def q11EdgeS001G029082P06LogP5 : Rat := ((592894440239325115936773164327911823106236930703553320885529261274804637240354484011612538401 : Rat) / 2298138276167067527743408595525303530128887743781327700438003917691294045400418493320119073433519646057351609878049)
def q11EdgeS001G029082P06LogP6 : Rat := ((2126046962207399324683819584373698652348851832676642871706933057849069988456464152787148060878855609526452345281 : Rat) / 171258204828953813002118821443403617799070320468618281215245645851577182150631826608411998575964390172212742541913972413270119100498696641)
theorem q11EdgeS001G029082P06LogH6_exact : hsum (q11EdgeS001G029082P06LogY ^ 2) 6 0 = q11EdgeS001G029082P06LogH6 := by
  have hBridge1 : q11EdgeS001G029082P06LogY = N3.frac (-1893641391) (272984265553) := rfl
  have hInt2 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1893641391 : Int) * (-1893641391 : Int) * (74520409239510822395809 : Int) = (3585877717708414881 : Int) * 272984265553 * 272984265553 := rfl
  have hBridge6 : (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) = N3.frac (3585877717708414881) (74520409239510822395809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P06LogY ^ 2) = (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) := pow_two q11EdgeS001G029082P06LogY
  have hBridge8 : (q11EdgeS001G029082P06LogY ^ 2) = N3.frac (3585877717708414881) (74520409239510822395809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G029082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G029082P06LogH5_exact : hsum (q11EdgeS001G029082P06LogY ^ 2) 5 1 = q11EdgeS001G029082P06LogH5 := by
  have hBridge1 : q11EdgeS001G029082P06LogY = N3.frac (-1893641391) (272984265553) := rfl
  have hInt2 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1893641391 : Int) * (-1893641391 : Int) * (74520409239510822395809 : Int) = (3585877717708414881 : Int) * 272984265553 * 272984265553 := rfl
  have hBridge6 : (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) = N3.frac (3585877717708414881) (74520409239510822395809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P06LogY ^ 2) = (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) := pow_two q11EdgeS001G029082P06LogY
  have hBridge8 : (q11EdgeS001G029082P06LogY ^ 2) = N3.frac (3585877717708414881) (74520409239510822395809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3585877717708414881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 74520409239510822395809 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G029082P06LogY ^ 2) * q11EdgeS001G029082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082P06LogY ^ 2) * q11EdgeS001G029082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082P06LogY ^ 2) * q11EdgeS001G029082P06LogH6)) = q11EdgeS001G029082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P06LogY ^ 2) 5 0 q11EdgeS001G029082P06LogH6 q11EdgeS001G029082P06LogH5 q11EdgeS001G029082P06LogH6_exact hBridge32
theorem q11EdgeS001G029082P06LogH4_exact : hsum (q11EdgeS001G029082P06LogY ^ 2) 4 2 = q11EdgeS001G029082P06LogH4 := by
  have hBridge1 : q11EdgeS001G029082P06LogY = N3.frac (-1893641391) (272984265553) := rfl
  have hInt2 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1893641391 : Int) * (-1893641391 : Int) * (74520409239510822395809 : Int) = (3585877717708414881 : Int) * 272984265553 * 272984265553 := rfl
  have hBridge6 : (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) = N3.frac (3585877717708414881) (74520409239510822395809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P06LogY ^ 2) = (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) := pow_two q11EdgeS001G029082P06LogY
  have hBridge8 : (q11EdgeS001G029082P06LogY ^ 2) = N3.frac (3585877717708414881) (74520409239510822395809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P06LogH4 = N3.frac (819756774534078422087828) (7377520514711571417185091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (819724501634619046353899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3585877717708414881 : Int) * (1 : Int) * (819724501634619046353899 : Int) = (3585877717708414881 : Int) * 74520409239510822395809 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G029082P06LogY ^ 2) * q11EdgeS001G029082P06LogH5) = N3.frac (3585877717708414881) (819724501634619046353899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (819724501634619046353899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7377520514711571417185091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 819724501634619046353899 + (3585877717708414881 : Int) * 9) * (7377520514711571417185091 : Int) = (819756774534078422087828 : Int) * 9 * 819724501634619046353899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082P06LogY ^ 2) * q11EdgeS001G029082P06LogH5)) = N3.frac (819756774534078422087828) (7377520514711571417185091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7377520514711571417185091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7377520514711571417185091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (819756774534078422087828 : Int) * 7377520514711571417185091 = (819756774534078422087828 : Int) * 7377520514711571417185091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082P06LogY ^ 2) * q11EdgeS001G029082P06LogH5)) = q11EdgeS001G029082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P06LogY ^ 2) 4 1 q11EdgeS001G029082P06LogH5 q11EdgeS001G029082P06LogH4 q11EdgeS001G029082P06LogH5_exact hBridge32
theorem q11EdgeS001G029082P06LogH3_exact : hsum (q11EdgeS001G029082P06LogY ^ 2) 3 3 = q11EdgeS001G029082P06LogH3 := by
  have hBridge1 : q11EdgeS001G029082P06LogY = N3.frac (-1893641391) (272984265553) := rfl
  have hInt2 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1893641391 : Int) * (-1893641391 : Int) * (74520409239510822395809 : Int) = (3585877717708414881 : Int) * 272984265553 * 272984265553 := rfl
  have hBridge6 : (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) = N3.frac (3585877717708414881) (74520409239510822395809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P06LogY ^ 2) = (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) := pow_two q11EdgeS001G029082P06LogY
  have hBridge8 : (q11EdgeS001G029082P06LogY ^ 2) = N3.frac (3585877717708414881) (74520409239510822395809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P06LogH3 = N3.frac (61088491640228335630138291203740348829613873655) (427603437278261085925893592588864677592878865037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P06LogH4 = N3.frac (819756774534078422087828) (7377520514711571417185091) := rfl
  have hInt19 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7377520514711571417185091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61086205325465869417984798941266382513268409291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3585877717708414881 : Int) * (819756774534078422087828 : Int) * (61086205325465869417984798941266382513268409291 : Int) = (326616394638030307641751781995188049352052 : Int) * 74520409239510822395809 * 7377520514711571417185091 := rfl
  have hBridge23 : ((q11EdgeS001G029082P06LogY ^ 2) * q11EdgeS001G029082P06LogH4) = N3.frac (326616394638030307641751781995188049352052) (61086205325465869417984798941266382513268409291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61086205325465869417984798941266382513268409291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (427603437278261085925893592588864677592878865037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61086205325465869417984798941266382513268409291 + (326616394638030307641751781995188049352052 : Int) * 7) * (427603437278261085925893592588864677592878865037 : Int) = (61088491640228335630138291203740348829613873655 : Int) * 7 * 61086205325465869417984798941266382513268409291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082P06LogY ^ 2) * q11EdgeS001G029082P06LogH4)) = N3.frac (61088491640228335630138291203740348829613873655) (427603437278261085925893592588864677592878865037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (427603437278261085925893592588864677592878865037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (427603437278261085925893592588864677592878865037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61088491640228335630138291203740348829613873655 : Int) * 427603437278261085925893592588864677592878865037 = (61088491640228335630138291203740348829613873655 : Int) * 427603437278261085925893592588864677592878865037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082P06LogY ^ 2) * q11EdgeS001G029082P06LogH4)) = q11EdgeS001G029082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P06LogY ^ 2) 3 2 q11EdgeS001G029082P06LogH4 q11EdgeS001G029082P06LogH3 q11EdgeS001G029082P06LogH4_exact hBridge32
theorem q11EdgeS001G029082P06LogH2_exact : hsum (q11EdgeS001G029082P06LogY ^ 2) 2 4 = q11EdgeS001G029082P06LogH2 := by
  have hBridge1 : q11EdgeS001G029082P06LogY = N3.frac (-1893641391) (272984265553) := rfl
  have hInt2 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1893641391 : Int) * (-1893641391 : Int) * (74520409239510822395809 : Int) = (3585877717708414881 : Int) * 272984265553 * 272984265553 := rfl
  have hBridge6 : (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) = N3.frac (3585877717708414881) (74520409239510822395809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P06LogY ^ 2) = (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) := pow_two q11EdgeS001G029082P06LogY
  have hBridge8 : (q11EdgeS001G029082P06LogY ^ 2) = N3.frac (3585877717708414881) (74520409239510822395809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P06LogH2 = N3.frac (31866278417502419411603097996112483235116065278480500354034802384730208) (159325915690987569268863892682981061123042862380271888088993605527149665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P06LogH3 = N3.frac (61088491640228335630138291203740348829613873655) (427603437278261085925893592588864677592878865037) := rfl
  have hInt19 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (427603437278261085925893592588864677592878865037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31865183138197513853772778536596212224608572476054377617798721105429933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3585877717708414881 : Int) * (61088491640228335630138291203740348829613873655 : Int) * (31865183138197513853772778536596212224608572476054377617798721105429933 : Int) = (219055860981111566063891903254202101498560485224547247216255860055 : Int) * 74520409239510822395809 * 427603437278261085925893592588864677592878865037 := rfl
  have hBridge23 : ((q11EdgeS001G029082P06LogY ^ 2) * q11EdgeS001G029082P06LogH3) = N3.frac (219055860981111566063891903254202101498560485224547247216255860055) (31865183138197513853772778536596212224608572476054377617798721105429933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31865183138197513853772778536596212224608572476054377617798721105429933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (159325915690987569268863892682981061123042862380271888088993605527149665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31865183138197513853772778536596212224608572476054377617798721105429933 + (219055860981111566063891903254202101498560485224547247216255860055 : Int) * 5) * (159325915690987569268863892682981061123042862380271888088993605527149665 : Int) = (31866278417502419411603097996112483235116065278480500354034802384730208 : Int) * 5 * 31865183138197513853772778536596212224608572476054377617798721105429933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082P06LogY ^ 2) * q11EdgeS001G029082P06LogH3)) = N3.frac (31866278417502419411603097996112483235116065278480500354034802384730208) (159325915690987569268863892682981061123042862380271888088993605527149665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (159325915690987569268863892682981061123042862380271888088993605527149665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (159325915690987569268863892682981061123042862380271888088993605527149665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31866278417502419411603097996112483235116065278480500354034802384730208 : Int) * 159325915690987569268863892682981061123042862380271888088993605527149665 = (31866278417502419411603097996112483235116065278480500354034802384730208 : Int) * 159325915690987569268863892682981061123042862380271888088993605527149665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082P06LogY ^ 2) * q11EdgeS001G029082P06LogH3)) = q11EdgeS001G029082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P06LogY ^ 2) 2 3 q11EdgeS001G029082P06LogH3 q11EdgeS001G029082P06LogH2 q11EdgeS001G029082P06LogH3_exact hBridge32
theorem q11EdgeS001G029082P06LogH1_exact : hsum (q11EdgeS001G029082P06LogY ^ 2) 1 5 = q11EdgeS001G029082P06LogH1 := by
  have hBridge1 : q11EdgeS001G029082P06LogY = N3.frac (-1893641391) (272984265553) := rfl
  have hInt2 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1893641391 : Int) * (-1893641391 : Int) * (74520409239510822395809 : Int) = (3585877717708414881 : Int) * 272984265553 * 272984265553 := rfl
  have hBridge6 : (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) = N3.frac (3585877717708414881) (74520409239510822395809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P06LogY ^ 2) = (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) := pow_two q11EdgeS001G029082P06LogY
  have hBridge8 : (q11EdgeS001G029082P06LogY ^ 2) = N3.frac (3585877717708414881) (74520409239510822395809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P06LogH1 = N3.frac (11873375245485363215428514430104836091518314746479857883181032658841056084789790228177764029729) (35619097319256577115835990957508454284510443864236593690728902093483271015542443773810635261955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P06LogH2 = N3.frac (31866278417502419411603097996112483235116065278480500354034802384730208) (159325915690987569268863892682981061123042862380271888088993605527149665) := rfl
  have hInt19 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (159325915690987569268863892682981061123042862380271888088993605527149665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11873032439752192371945330319169484761503481288078864563576300697827757005180814591270211753985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3585877717708414881 : Int) * (31866278417502419411603097996112483235116065278480500354034802384730208 : Int) * (11873032439752192371945330319169484761503481288078864563576300697827757005180814591270211753985 : Int) = (114268577723614494394703645117110004944486133664439868243987004433026536325212302517425248 : Int) * 74520409239510822395809 * 159325915690987569268863892682981061123042862380271888088993605527149665 := rfl
  have hBridge23 : ((q11EdgeS001G029082P06LogY ^ 2) * q11EdgeS001G029082P06LogH2) = N3.frac (114268577723614494394703645117110004944486133664439868243987004433026536325212302517425248) (11873032439752192371945330319169484761503481288078864563576300697827757005180814591270211753985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11873032439752192371945330319169484761503481288078864563576300697827757005180814591270211753985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35619097319256577115835990957508454284510443864236593690728902093483271015542443773810635261955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11873032439752192371945330319169484761503481288078864563576300697827757005180814591270211753985 + (114268577723614494394703645117110004944486133664439868243987004433026536325212302517425248 : Int) * 3) * (35619097319256577115835990957508454284510443864236593690728902093483271015542443773810635261955 : Int) = (11873375245485363215428514430104836091518314746479857883181032658841056084789790228177764029729 : Int) * 3 * 11873032439752192371945330319169484761503481288078864563576300697827757005180814591270211753985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082P06LogY ^ 2) * q11EdgeS001G029082P06LogH2)) = N3.frac (11873375245485363215428514430104836091518314746479857883181032658841056084789790228177764029729) (35619097319256577115835990957508454284510443864236593690728902093483271015542443773810635261955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35619097319256577115835990957508454284510443864236593690728902093483271015542443773810635261955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35619097319256577115835990957508454284510443864236593690728902093483271015542443773810635261955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11873375245485363215428514430104836091518314746479857883181032658841056084789790228177764029729 : Int) * 35619097319256577115835990957508454284510443864236593690728902093483271015542443773810635261955 = (11873375245485363215428514430104836091518314746479857883181032658841056084789790228177764029729 : Int) * 35619097319256577115835990957508454284510443864236593690728902093483271015542443773810635261955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082P06LogY ^ 2) * q11EdgeS001G029082P06LogH2)) = q11EdgeS001G029082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P06LogY ^ 2) 1 4 q11EdgeS001G029082P06LogH2 q11EdgeS001G029082P06LogH1 q11EdgeS001G029082P06LogH2_exact hBridge32
theorem q11EdgeS001G029082P06LogH0_exact : hsum (q11EdgeS001G029082P06LogY ^ 2) 0 6 = q11EdgeS001G029082P06LogH0 := by
  have hBridge1 : q11EdgeS001G029082P06LogY = N3.frac (-1893641391) (272984265553) := rfl
  have hInt2 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1893641391 : Int) * (-1893641391 : Int) * (74520409239510822395809 : Int) = (3585877717708414881 : Int) * 272984265553 * 272984265553 := rfl
  have hBridge6 : (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) = N3.frac (3585877717708414881) (74520409239510822395809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P06LogY ^ 2) = (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) := pow_two q11EdgeS001G029082P06LogY
  have hBridge8 : (q11EdgeS001G029082P06LogY ^ 2) = N3.frac (3585877717708414881) (74520409239510822395809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P06LogH0 = N3.frac (884797428481563257062717461090532134250997955488419195361505866220408073482231674918830025830139596685480589653047948) (884783236324320998181212309277241859099621781355811164668631508311148207479161119928245843271905063732080369803048865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P06LogH1 = N3.frac (11873375245485363215428514430104836091518314746479857883181032658841056084789790228177764029729) (35619097319256577115835990957508454284510443864236593690728902093483271015542443773810635261955) := rfl
  have hInt19 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35619097319256577115835990957508454284510443864236593690728902093483271015542443773810635261955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (884783236324320998181212309277241859099621781355811164668631508311148207479161119928245843271905063732080369803048865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3585877717708414881 : Int) * (11873375245485363215428514430104836091518314746479857883181032658841056084789790228177764029729 : Int) * (884783236324320998181212309277241859099621781355811164668631508311148207479161119928245843271905063732080369803048865 : Int) = (14192157242258881505151813290275151376174132608030692874357909259866003070554990584182558234532953400219849999083 : Int) * 74520409239510822395809 * 35619097319256577115835990957508454284510443864236593690728902093483271015542443773810635261955 := rfl
  have hBridge23 : ((q11EdgeS001G029082P06LogY ^ 2) * q11EdgeS001G029082P06LogH1) = N3.frac (14192157242258881505151813290275151376174132608030692874357909259866003070554990584182558234532953400219849999083) (884783236324320998181212309277241859099621781355811164668631508311148207479161119928245843271905063732080369803048865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (884783236324320998181212309277241859099621781355811164668631508311148207479161119928245843271905063732080369803048865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (884783236324320998181212309277241859099621781355811164668631508311148207479161119928245843271905063732080369803048865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 884783236324320998181212309277241859099621781355811164668631508311148207479161119928245843271905063732080369803048865 + (14192157242258881505151813290275151376174132608030692874357909259866003070554990584182558234532953400219849999083 : Int) * 1) * (884783236324320998181212309277241859099621781355811164668631508311148207479161119928245843271905063732080369803048865 : Int) = (884797428481563257062717461090532134250997955488419195361505866220408073482231674918830025830139596685480589653047948 : Int) * 1 * 884783236324320998181212309277241859099621781355811164668631508311148207479161119928245843271905063732080369803048865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082P06LogY ^ 2) * q11EdgeS001G029082P06LogH1)) = N3.frac (884797428481563257062717461090532134250997955488419195361505866220408073482231674918830025830139596685480589653047948) (884783236324320998181212309277241859099621781355811164668631508311148207479161119928245843271905063732080369803048865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (884783236324320998181212309277241859099621781355811164668631508311148207479161119928245843271905063732080369803048865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (884783236324320998181212309277241859099621781355811164668631508311148207479161119928245843271905063732080369803048865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (884797428481563257062717461090532134250997955488419195361505866220408073482231674918830025830139596685480589653047948 : Int) * 884783236324320998181212309277241859099621781355811164668631508311148207479161119928245843271905063732080369803048865 = (884797428481563257062717461090532134250997955488419195361505866220408073482231674918830025830139596685480589653047948 : Int) * 884783236324320998181212309277241859099621781355811164668631508311148207479161119928245843271905063732080369803048865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082P06LogY ^ 2) * q11EdgeS001G029082P06LogH1)) = q11EdgeS001G029082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P06LogY ^ 2) 0 5 q11EdgeS001G029082P06LogH1 q11EdgeS001G029082P06LogH0 q11EdgeS001G029082P06LogH1_exact hBridge32
theorem q11EdgeS001G029082P06LogP0_exact : (q11EdgeS001G029082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G029082P06LogP0 := by
  have hBridge1 : q11EdgeS001G029082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G029082P06LogP1_exact : (q11EdgeS001G029082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G029082P06LogP1 := by
  have hBridge1 : q11EdgeS001G029082P06LogP1 = N3.frac (3585877717708414881) (74520409239510822395809) := rfl
  have hBridge2 : q11EdgeS001G029082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082P06LogY = N3.frac (-1893641391) (272984265553) := rfl
  have hInt4 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1893641391 : Int) * (-1893641391 : Int) * (74520409239510822395809 : Int) = (3585877717708414881 : Int) * 272984265553 * 272984265553 := rfl
  have hBridge8 : (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) = N3.frac (3585877717708414881) (74520409239510822395809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P06LogY ^ 2) = (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) := pow_two q11EdgeS001G029082P06LogY
  have hBridge10 : (q11EdgeS001G029082P06LogY ^ 2) = N3.frac (3585877717708414881) (74520409239510822395809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3585877717708414881 : Int) * (74520409239510822395809 : Int) = (3585877717708414881 : Int) * 1 * 74520409239510822395809 := rfl
  have hBridge15 : (q11EdgeS001G029082P06LogP0 * (q11EdgeS001G029082P06LogY ^ 2)) = N3.frac (3585877717708414881) (74520409239510822395809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3585877717708414881 : Int) * 74520409239510822395809 = (3585877717708414881 : Int) * 74520409239510822395809 := rfl
  have hBridge19 : (q11EdgeS001G029082P06LogP0 * (q11EdgeS001G029082P06LogY ^ 2)) = q11EdgeS001G029082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P06LogY ^ 2) 0 q11EdgeS001G029082P06LogP0 q11EdgeS001G029082P06LogP1 q11EdgeS001G029082P06LogP0_exact hBridge19
theorem q11EdgeS001G029082P06LogP2_exact : (q11EdgeS001G029082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G029082P06LogP2 := by
  have hBridge1 : q11EdgeS001G029082P06LogP2 = N3.frac (12858519006357710361840064997622244161) (5553291393224169947089527176478762046660764481) := rfl
  have hBridge2 : q11EdgeS001G029082P06LogP1 = N3.frac (3585877717708414881) (74520409239510822395809) := rfl
  have hBridge3 : q11EdgeS001G029082P06LogY = N3.frac (-1893641391) (272984265553) := rfl
  have hInt4 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1893641391 : Int) * (-1893641391 : Int) * (74520409239510822395809 : Int) = (3585877717708414881 : Int) * 272984265553 * 272984265553 := rfl
  have hBridge8 : (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) = N3.frac (3585877717708414881) (74520409239510822395809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P06LogY ^ 2) = (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) := pow_two q11EdgeS001G029082P06LogY
  have hBridge10 : (q11EdgeS001G029082P06LogY ^ 2) = N3.frac (3585877717708414881) (74520409239510822395809) := hBridge9.trans hBridge8
  have hInt11 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5553291393224169947089527176478762046660764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3585877717708414881 : Int) * (3585877717708414881 : Int) * (5553291393224169947089527176478762046660764481 : Int) = (12858519006357710361840064997622244161 : Int) * 74520409239510822395809 * 74520409239510822395809 := rfl
  have hBridge15 : (q11EdgeS001G029082P06LogP1 * (q11EdgeS001G029082P06LogY ^ 2)) = N3.frac (12858519006357710361840064997622244161) (5553291393224169947089527176478762046660764481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5553291393224169947089527176478762046660764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5553291393224169947089527176478762046660764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12858519006357710361840064997622244161 : Int) * 5553291393224169947089527176478762046660764481 = (12858519006357710361840064997622244161 : Int) * 5553291393224169947089527176478762046660764481 := rfl
  have hBridge19 : (q11EdgeS001G029082P06LogP1 * (q11EdgeS001G029082P06LogY ^ 2)) = q11EdgeS001G029082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P06LogY ^ 2) 1 q11EdgeS001G029082P06LogP1 q11EdgeS001G029082P06LogP2 q11EdgeS001G029082P06LogP1_exact hBridge19
theorem q11EdgeS001G029082P06LogP3_exact : (q11EdgeS001G029082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G029082P06LogP3 := by
  have hBridge1 : q11EdgeS001G029082P06LogP3 = N3.frac (46109076787628261129387431822220659906786087817267759841) (413833547249318361737308812163587171748163278909797111919463910460129) := rfl
  have hBridge2 : q11EdgeS001G029082P06LogP2 = N3.frac (12858519006357710361840064997622244161) (5553291393224169947089527176478762046660764481) := rfl
  have hBridge3 : q11EdgeS001G029082P06LogY = N3.frac (-1893641391) (272984265553) := rfl
  have hInt4 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1893641391 : Int) * (-1893641391 : Int) * (74520409239510822395809 : Int) = (3585877717708414881 : Int) * 272984265553 * 272984265553 := rfl
  have hBridge8 : (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) = N3.frac (3585877717708414881) (74520409239510822395809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P06LogY ^ 2) = (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) := pow_two q11EdgeS001G029082P06LogY
  have hBridge10 : (q11EdgeS001G029082P06LogY ^ 2) = N3.frac (3585877717708414881) (74520409239510822395809) := hBridge9.trans hBridge8
  have hInt11 : (5553291393224169947089527176478762046660764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (413833547249318361737308812163587171748163278909797111919463910460129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12858519006357710361840064997622244161 : Int) * (3585877717708414881 : Int) * (413833547249318361737308812163587171748163278909797111919463910460129 : Int) = (46109076787628261129387431822220659906786087817267759841 : Int) * 5553291393224169947089527176478762046660764481 * 74520409239510822395809 := rfl
  have hBridge15 : (q11EdgeS001G029082P06LogP2 * (q11EdgeS001G029082P06LogY ^ 2)) = N3.frac (46109076787628261129387431822220659906786087817267759841) (413833547249318361737308812163587171748163278909797111919463910460129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (413833547249318361737308812163587171748163278909797111919463910460129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (413833547249318361737308812163587171748163278909797111919463910460129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46109076787628261129387431822220659906786087817267759841 : Int) * 413833547249318361737308812163587171748163278909797111919463910460129 = (46109076787628261129387431822220659906786087817267759841 : Int) * 413833547249318361737308812163587171748163278909797111919463910460129 := rfl
  have hBridge19 : (q11EdgeS001G029082P06LogP2 * (q11EdgeS001G029082P06LogY ^ 2)) = q11EdgeS001G029082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P06LogY ^ 2) 2 q11EdgeS001G029082P06LogP2 q11EdgeS001G029082P06LogP3 q11EdgeS001G029082P06LogP2_exact hBridge19
theorem q11EdgeS001G029082P06LogP4_exact : (q11EdgeS001G029082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G029082P06LogP4 := by
  have hBridge1 : q11EdgeS001G029082P06LogP4 = N3.frac (165341511036862479008855182511369692934013591333152965329874652829898593921) (30839045298057642524533325504336324055853198150854193671626755059292875338131985951351199361) := rfl
  have hBridge2 : q11EdgeS001G029082P06LogP3 = N3.frac (46109076787628261129387431822220659906786087817267759841) (413833547249318361737308812163587171748163278909797111919463910460129) := rfl
  have hBridge3 : q11EdgeS001G029082P06LogY = N3.frac (-1893641391) (272984265553) := rfl
  have hInt4 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1893641391 : Int) * (-1893641391 : Int) * (74520409239510822395809 : Int) = (3585877717708414881 : Int) * 272984265553 * 272984265553 := rfl
  have hBridge8 : (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) = N3.frac (3585877717708414881) (74520409239510822395809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P06LogY ^ 2) = (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) := pow_two q11EdgeS001G029082P06LogY
  have hBridge10 : (q11EdgeS001G029082P06LogY ^ 2) = N3.frac (3585877717708414881) (74520409239510822395809) := hBridge9.trans hBridge8
  have hInt11 : (413833547249318361737308812163587171748163278909797111919463910460129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30839045298057642524533325504336324055853198150854193671626755059292875338131985951351199361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46109076787628261129387431822220659906786087817267759841 : Int) * (3585877717708414881 : Int) * (30839045298057642524533325504336324055853198150854193671626755059292875338131985951351199361 : Int) = (165341511036862479008855182511369692934013591333152965329874652829898593921 : Int) * 413833547249318361737308812163587171748163278909797111919463910460129 * 74520409239510822395809 := rfl
  have hBridge15 : (q11EdgeS001G029082P06LogP3 * (q11EdgeS001G029082P06LogY ^ 2)) = N3.frac (165341511036862479008855182511369692934013591333152965329874652829898593921) (30839045298057642524533325504336324055853198150854193671626755059292875338131985951351199361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30839045298057642524533325504336324055853198150854193671626755059292875338131985951351199361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30839045298057642524533325504336324055853198150854193671626755059292875338131985951351199361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (165341511036862479008855182511369692934013591333152965329874652829898593921 : Int) * 30839045298057642524533325504336324055853198150854193671626755059292875338131985951351199361 = (165341511036862479008855182511369692934013591333152965329874652829898593921 : Int) * 30839045298057642524533325504336324055853198150854193671626755059292875338131985951351199361 := rfl
  have hBridge19 : (q11EdgeS001G029082P06LogP3 * (q11EdgeS001G029082P06LogY ^ 2)) = q11EdgeS001G029082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P06LogY ^ 2) 3 q11EdgeS001G029082P06LogP3 q11EdgeS001G029082P06LogP4 q11EdgeS001G029082P06LogP3_exact hBridge19
theorem q11EdgeS001G029082P06LogP5_exact : (q11EdgeS001G029082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G029082P06LogP5 := by
  have hBridge1 : q11EdgeS001G029082P06LogP5 = N3.frac (592894440239325115936773164327911823106236930703553320885529261274804637240354484011612538401) (2298138276167067527743408595525303530128887743781327700438003917691294045400418493320119073433519646057351609878049) := rfl
  have hBridge2 : q11EdgeS001G029082P06LogP4 = N3.frac (165341511036862479008855182511369692934013591333152965329874652829898593921) (30839045298057642524533325504336324055853198150854193671626755059292875338131985951351199361) := rfl
  have hBridge3 : q11EdgeS001G029082P06LogY = N3.frac (-1893641391) (272984265553) := rfl
  have hInt4 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1893641391 : Int) * (-1893641391 : Int) * (74520409239510822395809 : Int) = (3585877717708414881 : Int) * 272984265553 * 272984265553 := rfl
  have hBridge8 : (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) = N3.frac (3585877717708414881) (74520409239510822395809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P06LogY ^ 2) = (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) := pow_two q11EdgeS001G029082P06LogY
  have hBridge10 : (q11EdgeS001G029082P06LogY ^ 2) = N3.frac (3585877717708414881) (74520409239510822395809) := hBridge9.trans hBridge8
  have hInt11 : (30839045298057642524533325504336324055853198150854193671626755059292875338131985951351199361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2298138276167067527743408595525303530128887743781327700438003917691294045400418493320119073433519646057351609878049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (165341511036862479008855182511369692934013591333152965329874652829898593921 : Int) * (3585877717708414881 : Int) * (2298138276167067527743408595525303530128887743781327700438003917691294045400418493320119073433519646057351609878049 : Int) = (592894440239325115936773164327911823106236930703553320885529261274804637240354484011612538401 : Int) * 30839045298057642524533325504336324055853198150854193671626755059292875338131985951351199361 * 74520409239510822395809 := rfl
  have hBridge15 : (q11EdgeS001G029082P06LogP4 * (q11EdgeS001G029082P06LogY ^ 2)) = N3.frac (592894440239325115936773164327911823106236930703553320885529261274804637240354484011612538401) (2298138276167067527743408595525303530128887743781327700438003917691294045400418493320119073433519646057351609878049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2298138276167067527743408595525303530128887743781327700438003917691294045400418493320119073433519646057351609878049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2298138276167067527743408595525303530128887743781327700438003917691294045400418493320119073433519646057351609878049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (592894440239325115936773164327911823106236930703553320885529261274804637240354484011612538401 : Int) * 2298138276167067527743408595525303530128887743781327700438003917691294045400418493320119073433519646057351609878049 = (592894440239325115936773164327911823106236930703553320885529261274804637240354484011612538401 : Int) * 2298138276167067527743408595525303530128887743781327700438003917691294045400418493320119073433519646057351609878049 := rfl
  have hBridge19 : (q11EdgeS001G029082P06LogP4 * (q11EdgeS001G029082P06LogY ^ 2)) = q11EdgeS001G029082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P06LogY ^ 2) 4 q11EdgeS001G029082P06LogP4 q11EdgeS001G029082P06LogP5 q11EdgeS001G029082P06LogP4_exact hBridge19
theorem q11EdgeS001G029082P06LogP6_exact : (q11EdgeS001G029082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G029082P06LogP6 := by
  have hBridge1 : q11EdgeS001G029082P06LogP6 = N3.frac (2126046962207399324683819584373698652348851832676642871706933057849069988456464152787148060878855609526452345281) (171258204828953813002118821443403617799070320468618281215245645851577182150631826608411998575964390172212742541913972413270119100498696641) := rfl
  have hBridge2 : q11EdgeS001G029082P06LogP5 = N3.frac (592894440239325115936773164327911823106236930703553320885529261274804637240354484011612538401) (2298138276167067527743408595525303530128887743781327700438003917691294045400418493320119073433519646057351609878049) := rfl
  have hBridge3 : q11EdgeS001G029082P06LogY = N3.frac (-1893641391) (272984265553) := rfl
  have hInt4 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1893641391 : Int) * (-1893641391 : Int) * (74520409239510822395809 : Int) = (3585877717708414881 : Int) * 272984265553 * 272984265553 := rfl
  have hBridge8 : (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) = N3.frac (3585877717708414881) (74520409239510822395809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P06LogY ^ 2) = (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) := pow_two q11EdgeS001G029082P06LogY
  have hBridge10 : (q11EdgeS001G029082P06LogY ^ 2) = N3.frac (3585877717708414881) (74520409239510822395809) := hBridge9.trans hBridge8
  have hInt11 : (2298138276167067527743408595525303530128887743781327700438003917691294045400418493320119073433519646057351609878049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (171258204828953813002118821443403617799070320468618281215245645851577182150631826608411998575964390172212742541913972413270119100498696641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (592894440239325115936773164327911823106236930703553320885529261274804637240354484011612538401 : Int) * (3585877717708414881 : Int) * (171258204828953813002118821443403617799070320468618281215245645851577182150631826608411998575964390172212742541913972413270119100498696641 : Int) = (2126046962207399324683819584373698652348851832676642871706933057849069988456464152787148060878855609526452345281 : Int) * 2298138276167067527743408595525303530128887743781327700438003917691294045400418493320119073433519646057351609878049 * 74520409239510822395809 := rfl
  have hBridge15 : (q11EdgeS001G029082P06LogP5 * (q11EdgeS001G029082P06LogY ^ 2)) = N3.frac (2126046962207399324683819584373698652348851832676642871706933057849069988456464152787148060878855609526452345281) (171258204828953813002118821443403617799070320468618281215245645851577182150631826608411998575964390172212742541913972413270119100498696641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (171258204828953813002118821443403617799070320468618281215245645851577182150631826608411998575964390172212742541913972413270119100498696641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (171258204828953813002118821443403617799070320468618281215245645851577182150631826608411998575964390172212742541913972413270119100498696641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2126046962207399324683819584373698652348851832676642871706933057849069988456464152787148060878855609526452345281 : Int) * 171258204828953813002118821443403617799070320468618281215245645851577182150631826608411998575964390172212742541913972413270119100498696641 = (2126046962207399324683819584373698652348851832676642871706933057849069988456464152787148060878855609526452345281 : Int) * 171258204828953813002118821443403617799070320468618281215245645851577182150631826608411998575964390172212742541913972413270119100498696641 := rfl
  have hBridge19 : (q11EdgeS001G029082P06LogP5 * (q11EdgeS001G029082P06LogY ^ 2)) = q11EdgeS001G029082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P06LogY ^ 2) 5 q11EdgeS001G029082P06LogP5 q11EdgeS001G029082P06LogP6 q11EdgeS001G029082P06LogP5_exact hBridge19
def q11EdgeS001G029082P06LogPositive : QI := ⟨((746868922253 : Rat) / 1099511627776), ((746868922255 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G029082P06LogPositive_exact : logPos q11EdgeS001G029082P06LogArgument q11EdgeS001G029082P06LogK = q11EdgeS001G029082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G029082P06LogArgument q11EdgeS001G029082P06LogK q11EdgeS001G029082P06LogDown q11EdgeS001G029082P06LogUp q11EdgeS001G029082P06LogY q11EdgeS001G029082P06LogH0 q11EdgeS001G029082P06LogP6 q11EdgeS001G029082P06LogPositive
    q11EdgeS001G029082P06LogDown_exact q11EdgeS001G029082P06LogUp_exact q11EdgeS001G029082P06LogY_exact q11EdgeS001G029082P06LogH0_exact q11EdgeS001G029082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P06LogDown = N3.frac (135545312081) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G029082P06LogUp = N3.frac (1084362496649) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G029082P06LogY = N3.frac (-1893641391) (272984265553) := rfl
  have hBridge7 : q11EdgeS001G029082P06LogH0 = N3.frac (884797428481563257062717461090532134250997955488419195361505866220408073482231674918830025830139596685480589653047948) (884783236324320998181212309277241859099621781355811164668631508311148207479161119928245843271905063732080369803048865) := rfl
  have hBridge8 : q11EdgeS001G029082P06LogP6 = N3.frac (2126046962207399324683819584373698652348851832676642871706933057849069988456464152787148060878855609526452345281) (171258204828953813002118821443403617799070320468618281215245645851577182150631826608411998575964390172212742541913972413270119100498696641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (135545312081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135545312080 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G029082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (272984265553 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272984265552 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-1893641391 : Int) * 1 < (0 : Int) * 272984265553 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1893641390 rfl
  have hBridge16 : q11EdgeS001G029082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G029082P06LogY) = N3.frac (1893641391) (272984265553) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-1893641391) (272984265553))
  have hInt18 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (884783236324320998181212309277241859099621781355811164668631508311148207479161119928245843271905063732080369803048865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (241531901941601198999914091051210957163858561843497659355623914913913408820831259876165143585206150302043616915453933672195247345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-1893641391 : Int) * (884797428481563257062717461090532134250997955488419195361505866220408073482231674918830025830139596685480589653047948 : Int) * (241531901941601198999914091051210957163858561843497659355623914913913408820831259876165143585206150302043616915453933672195247345 : Int) = (-1675489033223050463958734867259463647633258511569246209495462716364273456856523402677553102205551475591672453294097923640415668 : Int) * 272984265553 * 884783236324320998181212309277241859099621781355811164668631508311148207479161119928245843271905063732080369803048865 := rfl
  have hBridge22 : (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogH0) = N3.frac (-1675489033223050463958734867259463647633258511569246209495462716364273456856523402677553102205551475591672453294097923640415668) (241531901941601198999914091051210957163858561843497659355623914913913408820831259876165143585206150302043616915453933672195247345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (241531901941601198999914091051210957163858561843497659355623914913913408820831259876165143585206150302043616915453933672195247345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (241531901941601198999914091051210957163858561843497659355623914913913408820831259876165143585206150302043616915453933672195247345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1675489033223050463958734867259463647633258511569246209495462716364273456856523402677553102205551475591672453294097923640415668 : Int) * (241531901941601198999914091051210957163858561843497659355623914913913408820831259876165143585206150302043616915453933672195247345 : Int) = (-3350978066446100927917469734518927295266517023138492418990925432728546913713046805355106204411102951183344906588195847280831336 : Int) * 1 * 241531901941601198999914091051210957163858561843497659355623914913913408820831259876165143585206150302043616915453933672195247345 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogH0)) = N3.frac (-3350978066446100927917469734518927295266517023138492418990925432728546913713046805355106204411102951183344906588195847280831336) (241531901941601198999914091051210957163858561843497659355623914913913408820831259876165143585206150302043616915453933672195247345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (171258204828953813002118821443403617799070320468618281215245645851577182150631826608411998575964390172212742541913972413270119100498696641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46750795265157194631742308504565483961422329759326104282253048939273938316083530201604192362892520929843026711672264078145246453650473698577133107473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1893641391 : Int) * (2126046962207399324683819584373698652348851832676642871706933057849069988456464152787148060878855609526452345281 : Int) * (46750795265157194631742308504565483961422329759326104282253048939273938316083530201604192362892520929843026711672264078145246453650473698577133107473 : Int) = (4025970526845744087686728752946452579848705201682697260789351260009196360997052721225491580925588818911824070413125125871 : Int) * 272984265553 * 171258204828953813002118821443403617799070320468618281215245645851577182150631826608411998575964390172212742541913972413270119100498696641 := rfl
  have hBridge32 : ((-q11EdgeS001G029082P06LogY) * q11EdgeS001G029082P06LogP6) = N3.frac (4025970526845744087686728752946452579848705201682697260789351260009196360997052721225491580925588818911824070413125125871) (46750795265157194631742308504565483961422329759326104282253048939273938316083530201604192362892520929843026711672264078145246453650473698577133107473) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (272984265553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-1893641391 : Int) * (-1893641391 : Int) * (74520409239510822395809 : Int) = (3585877717708414881 : Int) * 272984265553 * 272984265553 := rfl
  have hBridge37 : (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) = N3.frac (3585877717708414881) (74520409239510822395809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G029082P06LogY ^ 2) = (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogY) := pow_two q11EdgeS001G029082P06LogY
  have hBridge39 : (q11EdgeS001G029082P06LogY ^ 2) = N3.frac (3585877717708414881) (74520409239510822395809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 74520409239510822395809 - (3585877717708414881 : Int) * 1) * (74520409239510822395809 : Int) = (74516823361793113980928 : Int) * 1 * 74520409239510822395809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G029082P06LogY ^ 2)) = N3.frac (74516823361793113980928) (74520409239510822395809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (46750795265157194631742308504565483961422329759326104282253048939273938316083530201604192362892520929843026711672264078145246453650473698577133107473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (74520409239510822395809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (46748545644727874835460838536497032460287310567872131825996908209637319357854120788219877842645558462751731353870222777166989072337717571303050838016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (74516823361793113980928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4025970526845744087686728752946452579848705201682697260789351260009196360997052721225491580925588818911824070413125125871 : Int) * 74520409239510822395809 * (46748545644727874835460838536497032460287310567872131825996908209637319357854120788219877842645558462751731353870222777166989072337717571303050838016 : Int) = (4025970526845744087686728752946452579848705201682697260789351260009196360997052721225491580925588818911824070413125125871 : Int) * 46750795265157194631742308504565483961422329759326104282253048939273938316083530201604192362892520929843026711672264078145246453650473698577133107473 * (74516823361793113980928 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G029082P06LogY) * q11EdgeS001G029082P06LogP6) / ((1 : Rat) - (q11EdgeS001G029082P06LogY ^ 2))) = N3.frac (4025970526845744087686728752946452579848705201682697260789351260009196360997052721225491580925588818911824070413125125871) (46748545644727874835460838536497032460287310567872131825996908209637319357854120788219877842645558462751731353870222777166989072337717571303050838016) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (46748545644727874835460838536497032460287310567872131825996908209637319357854120788219877842645558462751731353870222777166989072337717571303050838016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (23374272822363937417730419268248516230143655283936065912998454104818659678927060394109938921322779231375865676935111388583494536168858785651525419008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4025970526845744087686728752946452579848705201682697260789351260009196360997052721225491580925588818911824070413125125871 : Int) * (23374272822363937417730419268248516230143655283936065912998454104818659678927060394109938921322779231375865676935111388583494536168858785651525419008 : Int) = (4025970526845744087686728752946452579848705201682697260789351260009196360997052721225491580925588818911824070413125125871 : Int) * 1 * 46748545644727874835460838536497032460287310567872131825996908209637319357854120788219877842645558462751731353870222777166989072337717571303050838016 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G029082P06LogY) * q11EdgeS001G029082P06LogP6) / ((1 : Rat) - (q11EdgeS001G029082P06LogY ^ 2)))) = N3.frac (4025970526845744087686728752946452579848705201682697260789351260009196360997052721225491580925588818911824070413125125871) (23374272822363937417730419268248516230143655283936065912998454104818659678927060394109938921322779231375865676935111388583494536168858785651525419008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G029082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G029082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G029082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G029082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1084362496649 : Int) * 137438953472 - (135545312081 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS001G029082P06LogUp - q11EdgeS001G029082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1084362496648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (135545312081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (1084362496648 : Int) = (1 : Int) * 1099511627776 * (135545312081 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G029082P06LogUp - q11EdgeS001G029082P06LogDown) / q11EdgeS001G029082P06LogDown) = N3.frac (1) (1084362496648) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (241531901941601198999914091051210957163858561843497659355623914913913408820831259876165143585206150302043616915453933672195247345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (23374272822363937417730419268248516230143655283936065912998454104818659678927060394109938921322779231375865676935111388583494536168858785651525419008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8999095036610115905826211418275678748605307284315385376504404830355183976386918251732326484709270004079708285620017884604645396425010632475837286318080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3350978066446100927917469734518927295266517023138492418990925432728546913713046805355106204411102951183344906588195847280831336 : Int) * 23374272822363937417730419268248516230143655283936065912998454104818659678927060394109938921322779231375865676935111388583494536168858785651525419008 - (4025970526845744087686728752946452579848705201682697260789351260009196360997052721225491580925588818911824070413125125871 : Int) * 241531901941601198999914091051210957163858561843497659355623914913913408820831259876165143585206150302043616915453933672195247345) * (8999095036610115905826211418275678748605307284315385376504404830355183976386918251732326484709270004079708285620017884604645396425010632475837286318080 : Int) = (-124852120333303565713542884050646037218790374837902378100759664213578432672845923573748015393112848319359217824248212179738933845410196289493317840239 : Int) * 241531901941601198999914091051210957163858561843497659355623914913913408820831259876165143585206150302043616915453933672195247345 * 23374272822363937417730419268248516230143655283936065912998454104818659678927060394109938921322779231375865676935111388583494536168858785651525419008 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P06LogY) * q11EdgeS001G029082P06LogP6) / ((1 : Rat) - (q11EdgeS001G029082P06LogY ^ 2))))) = N3.frac (-124852120333303565713542884050646037218790374837902378100759664213578432672845923573748015393112848319359217824248212179738933845410196289493317840239) (8999095036610115905826211418275678748605307284315385376504404830355183976386918251732326484709270004079708285620017884604645396425010632475837286318080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G029082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8999095036610115905826211418275678748605307284315385376504404830355183976386918251732326484709270004079708285620017884604645396425010632475837286318080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (858220580731402960379239217593734621868639686996019876146736605678099057806674790547592781516005516441317394792558468304123439447880805251678208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-124852120333303565713542884050646037218790374837902378100759664213578432672845923573748015393112848319359217824248212179738933845410196289493317840239 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 8999095036610115905826211418275678748605307284315385376504404830355183976386918251732326484709270004079708285620017884604645396425010632475837286318080) * (858220580731402960379239217593734621868639686996019876146736605678099057806674790547592781516005516441317394792558468304123439447880805251678208000000000000000000000 : Int) = (582966349781417473662441389493087037620367111951089417530140805929742025712737649647996670198418905697715300302363476219762417189654347638885204272192794139663975361 : Int) * 8999095036610115905826211418275678748605307284315385376504404830355183976386918251732326484709270004079708285620017884604645396425010632475837286318080 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P06LogY) * q11EdgeS001G029082P06LogP6) / ((1 : Rat) - (q11EdgeS001G029082P06LogY ^ 2))))) + ((q11EdgeS001G029082P06LogK : Rat) * L2.lo)) = N3.frac (582966349781417473662441389493087037620367111951089417530140805929742025712737649647996670198418905697715300302363476219762417189654347638885204272192794139663975361) (858220580731402960379239217593734621868639686996019876146736605678099057806674790547592781516005516441317394792558468304123439447880805251678208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (241531901941601198999914091051210957163858561843497659355623914913913408820831259876165143585206150302043616915453933672195247345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (23374272822363937417730419268248516230143655283936065912998454104818659678927060394109938921322779231375865676935111388583494536168858785651525419008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8999095036610115905826211418275678748605307284315385376504404830355183976386918251732326484709270004079708285620017884604645396425010632475837286318080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3350978066446100927917469734518927295266517023138492418990925432728546913713046805355106204411102951183344906588195847280831336 : Int) * 23374272822363937417730419268248516230143655283936065912998454104818659678927060394109938921322779231375865676935111388583494536168858785651525419008 + (4025970526845744087686728752946452579848705201682697260789351260009196360997052721225491580925588818911824070413125125871 : Int) * 241531901941601198999914091051210957163858561843497659355623914913913408820831259876165143585206150302043616915453933672195247345) * (8999095036610115905826211418275678748605307284315385376504404830355183976386918251732326484709270004079708285620017884604645396425010632475837286318080 : Int) = (-124852120333303565713542880950648731547567427319121238331991177730075427377169032765947545186031650351628622480619694867035543283305662071386970919569 : Int) * 241531901941601198999914091051210957163858561843497659355623914913913408820831259876165143585206150302043616915453933672195247345 * 23374272822363937417730419268248516230143655283936065912998454104818659678927060394109938921322779231375865676935111388583494536168858785651525419008 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P06LogY) * q11EdgeS001G029082P06LogP6) / ((1 : Rat) - (q11EdgeS001G029082P06LogY ^ 2))))) = N3.frac (-124852120333303565713542880950648731547567427319121238331991177730075427377169032765947545186031650351628622480619694867035543283305662071386970919569) (8999095036610115905826211418275678748605307284315385376504404830355183976386918251732326484709270004079708285620017884604645396425010632475837286318080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8999095036610115905826211418275678748605307284315385376504404830355183976386918251732326484709270004079708285620017884604645396425010632475837286318080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1084362496648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8999095036610115905826211418275678748605307284315385376504404830355183976386918251732326484709270004079708285620017884604645396425010632475837286318080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-124852120333303565713542880950648731547567427319121238331991177730075427377169032765947545186031650351628622480619694867035543283305662071386970919569 : Int) * 1084362496648 + (1 : Int) * 8999095036610115905826211418275678748605307284315385376504404830355183976386918251732326484709270004079708285620017884604645396425010632475837286318080) * (8999095036610115905826211418275678748605307284315385376504404830355183976386918251732326484709270004079708285620017884604645396425010632475837286318080 : Int) = (-124852120325004592755304032538016580124571288741396202841691850392595802191323074795856759708410799938879785640896992014096126946372607896399724286609 : Int) * 8999095036610115905826211418275678748605307284315385376504404830355183976386918251732326484709270004079708285620017884604645396425010632475837286318080 * 1084362496648 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P06LogY) * q11EdgeS001G029082P06LogP6) / ((1 : Rat) - (q11EdgeS001G029082P06LogY ^ 2))))) + ((q11EdgeS001G029082P06LogUp - q11EdgeS001G029082P06LogDown) / q11EdgeS001G029082P06LogDown)) = N3.frac (-124852120325004592755304032538016580124571288741396202841691850392595802191323074795856759708410799938879785640896992014096126946372607896399724286609) (8999095036610115905826211418275678748605307284315385376504404830355183976386918251732326484709270004079708285620017884604645396425010632475837286318080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G029082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8999095036610115905826211418275678748605307284315385376504404830355183976386918251732326484709270004079708285620017884604645396425010632475837286318080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (858220580731402960379239217593734621868639686996019876146736605678099057806674790547592781516005516441317394792558468304123439447880805251678208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-124852120325004592755304032538016580124571288741396202841691850392595802191323074795856759708410799938879785640896992014096126946372607896399724286609 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 8999095036610115905826211418275678748605307284315385376504404830355183976386918251732326484709270004079708285620017884604645396425010632475837286318080) * (858220580731402960379239217593734621868639686996019876146736605678099057806674790547592781516005516441317394792558468304123439447880805251678208000000000000000000000 : Int) = (582966349782208925399581849178340140209024996311858866192676771000971771182596510961649322906576346515759176823289044816575858960652120454370036935734112139739872319 : Int) * 8999095036610115905826211418275678748605307284315385376504404830355183976386918251732326484709270004079708285620017884604645396425010632475837286318080 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P06LogY) * q11EdgeS001G029082P06LogP6) / ((1 : Rat) - (q11EdgeS001G029082P06LogY ^ 2))))) + ((q11EdgeS001G029082P06LogUp - q11EdgeS001G029082P06LogDown) / q11EdgeS001G029082P06LogDown)) + ((q11EdgeS001G029082P06LogK : Rat) * L2.hi)) = N3.frac (582966349782208925399581849178340140209024996311858866192676771000971771182596510961649322906576346515759176823289044816575858960652120454370036935734112139739872319) (858220580731402960379239217593734621868639686996019876146736605678099057806674790547592781516005516441317394792558468304123439447880805251678208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (858220580731402960379239217593734621868639686996019876146736605678099057806674790547592781516005516441317394792558468304123439447880805251678208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (746868922253 : Int) * 858220580731402960379239217593734621868639686996019876146736605678099057806674790547592781516005516441317394792558468304123439447880805251678208000000000000000000000 ≤ (582966349781417473662441389493087037620367111951089417530140805929742025712737649647996670198418905697715300302363476219762417189654347638885204272192794139663975361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 592600772104485915435819192892184826137724766813115904425884233321872895764079832909860371098196271452472991611708567871012696099367554794605833399611034840267227136 rfl
  have hInt115 : (582966349781417473662441389493087037620367111951089417530140805929742025712737649647996670198418905697715300302363476219762417189654347638885204272192794139663975361 : Int) * 1099511627776 < ((746868922253 : Int)+1) * 858220580731402960379239217593734621868639686996019876146736605678099057806674790547592781516005516441317394792558468304123439447880805251678208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265619808626917044943420024701549795730914920182903971720852372356226162042594957637732410417809244988844403180849900433110743348513250457072374600388965159732772863 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P06LogY) * q11EdgeS001G029082P06LogP6) / ((1 : Rat) - (q11EdgeS001G029082P06LogY ^ 2))))) + ((q11EdgeS001G029082P06LogK : Rat) * L2.lo))) = N3.frac (746868922253) 1099511627776 := root129_rdn_cert (746868922253 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (858220580731402960379239217593734621868639686996019876146736605678099057806674790547592781516005516441317394792558468304123439447880805251678208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((746868922255 : Int)-1) * 858220580731402960379239217593734621868639686996019876146736605678099057806674790547592781516005516441317394792558468304123439447880805251678208000000000000000000000 < (582966349782208925399581849178340140209024996311858866192676771000971771182596510961649322906576346515759176823289044816575858960652120454370036935734112139739872319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 604590579182532659138123425107999992955074814612081091890044855278452385909466913768870017115998460723175250839845707793642672675857610072215908295509390674093932543 rfl
  have hInt119 : (582966349782208925399581849178340140209024996311858866192676771000971771182596510961649322906576346515759176823289044816575858960652120454370036935734112139739872319 : Int) * 1099511627776 ≤ (746868922255 : Int) * 858220580731402960379239217593734621868639686996019876146736605678099057806674790547592781516005516441317394792558468304123439447880805251678208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 253630001548870301241115792485734628913564872383938784256691750399646671897207876778722764400007055718142143952712760510480766772023195179462299704490609325906067456 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P06LogY) * q11EdgeS001G029082P06LogP6) / ((1 : Rat) - (q11EdgeS001G029082P06LogY ^ 2))))) + ((q11EdgeS001G029082P06LogUp - q11EdgeS001G029082P06LogDown) / q11EdgeS001G029082P06LogDown)) + ((q11EdgeS001G029082P06LogK : Rat) * L2.hi))) = N3.frac (746868922255) 1099511627776 := root129_rup_cert (746868922255 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G029082P06LogPositive.lo = N3.frac (746868922253) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G029082P06LogPositive.hi = N3.frac (746868922255) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (746868922253 : Int) * 1099511627776 = (746868922253 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P06LogY) * q11EdgeS001G029082P06LogP6) / ((1 : Rat) - (q11EdgeS001G029082P06LogY ^ 2))))) + ((q11EdgeS001G029082P06LogK : Rat) * L2.lo))) = q11EdgeS001G029082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (746868922255 : Int) * 1099511627776 = (746868922255 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G029082P06LogY * q11EdgeS001G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P06LogY) * q11EdgeS001G029082P06LogP6) / ((1 : Rat) - (q11EdgeS001G029082P06LogY ^ 2))))) + ((q11EdgeS001G029082P06LogUp - q11EdgeS001G029082P06LogDown) / q11EdgeS001G029082P06LogDown)) + ((q11EdgeS001G029082P06LogK : Rat) * L2.hi))) = q11EdgeS001G029082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G029082P06LogValue : QI := ⟨((746868922253 : Rat) / 1099511627776), ((746868922255 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G029082P06LogValue_exact : logI q11EdgeS001G029082P06LogArgument = q11EdgeS001G029082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G029082P06LogArgument q11EdgeS001G029082P06LogK q11EdgeS001G029082P06LogPositive q11EdgeS001G029082P06LogValue q11EdgeS001G029082P06LogK_exact q11EdgeS001G029082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P06LogArgument = N3.frac (309951654902502723678858630835157285121) (157140923661208226299241533278025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (157140923661208226299241533278025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157140923661208226299241533278024999999 rfl
  have hInt7 : (0 : Int) * 157140923661208226299241533278025000000 < (309951654902502723678858630835157285121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309951654902502723678858630835157285120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G029082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082P06LogPositive.lo = N3.frac (746868922253) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G029082P06LogPositive.hi = N3.frac (746868922255) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G029082P06LogValue.lo = N3.frac (746868922253) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G029082P06LogValue.hi = N3.frac (746868922255) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (746868922253 : Int) * 1099511627776 = (746868922253 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G029082P06LogPositive.lo = q11EdgeS001G029082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (746868922255 : Int) * 1099511627776 = (746868922255 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G029082P06LogPositive.hi = q11EdgeS001G029082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G029082P06AtanMagnitude : Rat := ((5846356215998469163 : Rat) / 509108792500000000)
def q11EdgeS001G029082P06AtanReduced : Rat := ((509108792500000000 : Rat) / 5846356215998469163)
def q11EdgeS001G029082P06AtanRatio : Rat := ((509108792500000000 : Rat) / 5846356215998469163)
def q11EdgeS001G029082P06AtanDown : Rat := ((95746994619 : Rat) / 1099511627776)
def q11EdgeS001G029082P06AtanUp : Rat := ((23936748655 : Rat) / 274877906944)
def q11EdgeS001G029082P06AtanIndex : Nat := 0
theorem q11EdgeS001G029082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G029082P06AtanArgument = q11EdgeS001G029082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G029082P06AtanArgument = N3.frac (5846356215998469163) (509108792500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (509108792500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 509108792499999999 rfl
  have hInt5 : (0 : Int) * 509108792500000000 ≤ (5846356215998469163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5846356215998469163 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G029082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G029082P06AtanMagnitude = N3.frac (5846356215998469163) (509108792500000000) := rfl
  have hInt8 : (509108792500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (509108792500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5846356215998469163 : Int) * 509108792500000000 = (5846356215998469163 : Int) * 509108792500000000 := rfl
  have hBridge11 : q11EdgeS001G029082P06AtanArgument = q11EdgeS001G029082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G029082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G029082P06AtanMagnitude = q11EdgeS001G029082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G029082P06AtanMagnitude = N3.frac (5846356215998469163) (509108792500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (509108792500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 509108792499999999 rfl
  have hInt5 : (1 : Int) * 509108792500000000 < (5846356215998469163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5337247423498469162 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G029082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (509108792500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5846356215998469163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5846356215998469163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 509108792500000000 * (5846356215998469163 : Int) = (509108792500000000 : Int) * 1 * (5846356215998469163 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G029082P06AtanMagnitude) = N3.frac (509108792500000000) (5846356215998469163) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G029082P06AtanReduced = N3.frac (509108792500000000) (5846356215998469163) := rfl
  have hInt14 : (5846356215998469163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5846356215998469163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (509108792500000000 : Int) * 5846356215998469163 = (509108792500000000 : Int) * 5846356215998469163 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G029082P06AtanMagnitude) = q11EdgeS001G029082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G029082P06AtanIndex_exact : atIdx q11EdgeS001G029082P06AtanReduced = q11EdgeS001G029082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G029082P06AtanReduced = N3.frac (509108792500000000) (5846356215998469163) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5846356215998469163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5846356215998469162 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (509108792500000000 : Int) * 8 < (1 : Int) * 5846356215998469163 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1773485875998469162 rfl
  have hBridge13 : q11EdgeS001G029082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G029082P06AtanIndex]
theorem q11EdgeS001G029082P06AtanRatio_exact : (q11EdgeS001G029082P06AtanReduced - (q11EdgeS001G029082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G029082P06AtanReduced * ((q11EdgeS001G029082P06AtanIndex : Rat) / 4)) = q11EdgeS001G029082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G029082P06AtanReduced = N3.frac (509108792500000000) (5846356215998469163) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G029082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G029082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G029082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G029082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5846356215998469163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5846356215998469163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((509108792500000000 : Int) * 1 - (0 : Int) * 5846356215998469163) * (5846356215998469163 : Int) = (509108792500000000 : Int) * 5846356215998469163 * 1 := rfl
  have hBridge16 : (q11EdgeS001G029082P06AtanReduced - ((q11EdgeS001G029082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (509108792500000000) (5846356215998469163) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5846356215998469163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (509108792500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5846356215998469163 * 1 := rfl
  have hBridge22 : (q11EdgeS001G029082P06AtanReduced * ((q11EdgeS001G029082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G029082P06AtanReduced * ((q11EdgeS001G029082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5846356215998469163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5846356215998469163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (509108792500000000 : Int) * 1 * (5846356215998469163 : Int) = (509108792500000000 : Int) * 5846356215998469163 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082P06AtanReduced - ((q11EdgeS001G029082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082P06AtanReduced * ((q11EdgeS001G029082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (509108792500000000) (5846356215998469163) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G029082P06AtanRatio = N3.frac (509108792500000000) (5846356215998469163) := rfl
  have hInt35 : (5846356215998469163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5846356215998469163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (509108792500000000 : Int) * 5846356215998469163 = (509108792500000000 : Int) * 5846356215998469163 := rfl
  have hBridge38 : ((q11EdgeS001G029082P06AtanReduced - ((q11EdgeS001G029082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082P06AtanReduced * ((q11EdgeS001G029082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G029082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G029082P06AtanDown_exact : rdn q11EdgeS001G029082P06AtanRatio = q11EdgeS001G029082P06AtanDown := by
  have hBridge1 : q11EdgeS001G029082P06AtanRatio = N3.frac (509108792500000000) (5846356215998469163) := rfl
  have hInt2 : 0 < (5846356215998469163 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (95746994619 : Int) * 5846356215998469163 ≤ (509108792500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2786191818001566103 rfl
  have hInt4 : (509108792500000000 : Int) * 1099511627776 < ((95746994619 : Int)+1) * 5846356215998469163 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3060164397996903059 rfl
  have hBridge5 : (rdn q11EdgeS001G029082P06AtanRatio) = N3.frac (95746994619) 1099511627776 := root129_rdn_cert (95746994619 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082P06AtanDown = N3.frac (95746994619) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95746994619 : Int) * 1099511627776 = (95746994619 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G029082P06AtanRatio) = q11EdgeS001G029082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G029082P06AtanUp_exact : rup q11EdgeS001G029082P06AtanRatio = q11EdgeS001G029082P06AtanUp := by
  have hBridge1 : q11EdgeS001G029082P06AtanRatio = N3.frac (509108792500000000) (5846356215998469163) := rfl
  have hInt2 : 0 < (5846356215998469163 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((95746994620 : Int)-1) * 5846356215998469163 < (509108792500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2786191818001566102 rfl
  have hInt4 : (509108792500000000 : Int) * 1099511627776 ≤ (95746994620 : Int) * 5846356215998469163 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3060164397996903060 rfl
  have hBridge5 : (rup q11EdgeS001G029082P06AtanRatio) = N3.frac (95746994620) 1099511627776 := root129_rup_cert (95746994620 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082P06AtanUp = N3.frac (23936748655) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95746994620 : Int) * 274877906944 = (23936748655 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G029082P06AtanRatio) = q11EdgeS001G029082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G029082P06AtanH0 : Rat := ((991664599008396920073631850639238004433009206875270402798534533511761155281503861738858499603387050117924251024695027658357 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G029082P06AtanH1 : Rat := ((818633523312474845796087474788193529573848464144070070290679631412891347866916926299108749071332169 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G029082P06AtanH2 : Rat := ((135314636961927992923723439092057389618080808034463859766833263878014487877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G029082P06AtanH3 : Rat := ((15982286699071127120459288085377907645925584765975 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G029082P06AtanH4 : Rat := ((13215676632953783587171487 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G029082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082P06AtanP1 : Rat := ((9167486978570814955161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G029082P06AtanP2 : Rat := ((84042817502265449820898072499951454440535921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G029082P06AtanP3 : Rat := ((770461435094421893836555270664040292950584447749887984086424838281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G029082P06AtanP4 : Rat := ((7063195173719095821711421049321384797578580500752104661002067188495888680430165691318241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G029082P06AtanP5 : Rat := ((64751749782174036211853519430608558125278780505077883175740396930463404971910737445694934508647320303396391801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G029082P06AtanP6 : Rat := ((593610822967756080650375552620941488219332179257245626204036167186347487542370951855777906328145934990019782713599483679897003034961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G029082P06AtanH6_exact : hsum (-q11EdgeS001G029082P06AtanDown ^ 2) 6 0 = q11EdgeS001G029082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G029082P06AtanDown = N3.frac (95746994619) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95746994619 : Int) * (95746994619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9167486978570814955161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P06AtanDown ^ 2) = (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) := pow_two q11EdgeS001G029082P06AtanDown
  have hBridge8 : (q11EdgeS001G029082P06AtanDown ^ 2) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P06AtanDown ^ 2)) = N3.frac (-9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G029082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G029082P06AtanH5_exact : hsum (-q11EdgeS001G029082P06AtanDown ^ 2) 5 1 = q11EdgeS001G029082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G029082P06AtanDown = N3.frac (95746994619) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95746994619 : Int) * (95746994619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9167486978570814955161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P06AtanDown ^ 2) = (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) := pow_two q11EdgeS001G029082P06AtanDown
  have hBridge8 : (q11EdgeS001G029082P06AtanDown ^ 2) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P06AtanDown ^ 2)) = N3.frac (-9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9167486978570814955161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P06AtanDown ^ 2)) * q11EdgeS001G029082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082P06AtanDown ^ 2)) * q11EdgeS001G029082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082P06AtanDown ^ 2)) * q11EdgeS001G029082P06AtanH6)) = q11EdgeS001G029082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P06AtanDown ^ 2) 5 0 q11EdgeS001G029082P06AtanH6 q11EdgeS001G029082P06AtanH5 q11EdgeS001G029082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_80a0d43af0d16489 : q11EdgeS001G029082P06AtanH4 = N3.frac (13215676632953783587171487) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G029082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P06AtanH4_exact : hsum (-q11EdgeS001G029082P06AtanDown ^ 2) 4 2 = q11EdgeS001G029082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G029082P06AtanDown = N3.frac (95746994619) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95746994619 : Int) * (95746994619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9167486978570814955161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P06AtanDown ^ 2) = (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) := pow_two q11EdgeS001G029082P06AtanDown
  have hBridge8 : (q11EdgeS001G029082P06AtanDown ^ 2) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P06AtanDown ^ 2)) = N3.frac (-9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P06AtanH4 = N3.frac (13215676632953783587171487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_80a0d43af0d16489
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9167486978570814955161 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9167486978570814955161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P06AtanDown ^ 2)) * q11EdgeS001G029082P06AtanH5) = N3.frac (-9167486978570814955161) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9167486978570814955161 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13215676632953783587171487 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082P06AtanDown ^ 2)) * q11EdgeS001G029082P06AtanH5)) = N3.frac (13215676632953783587171487) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13215676632953783587171487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13215676632953783587171487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082P06AtanDown ^ 2)) * q11EdgeS001G029082P06AtanH5)) = q11EdgeS001G029082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P06AtanDown ^ 2) 4 1 q11EdgeS001G029082P06AtanH5 q11EdgeS001G029082P06AtanH4 q11EdgeS001G029082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7309941054c9cee6 : q11EdgeS001G029082P06AtanH3 = N3.frac (15982286699071127120459288085377907645925584765975) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G029082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P06AtanH3_exact : hsum (-q11EdgeS001G029082P06AtanDown ^ 2) 3 3 = q11EdgeS001G029082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G029082P06AtanDown = N3.frac (95746994619) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95746994619 : Int) * (95746994619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9167486978570814955161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P06AtanDown ^ 2) = (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) := pow_two q11EdgeS001G029082P06AtanDown
  have hBridge8 : (q11EdgeS001G029082P06AtanDown ^ 2) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P06AtanDown ^ 2)) = N3.frac (-9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P06AtanH3 = N3.frac (15982286699071127120459288085377907645925584765975) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7309941054c9cee6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P06AtanH4 = N3.frac (13215676632953783587171487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_80a0d43af0d16489
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9167486978570814955161 : Int) * (13215676632953783587171487 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-13461615938400711397320724928743652898524743823 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P06AtanDown ^ 2)) * q11EdgeS001G029082P06AtanH4) = N3.frac (-13461615938400711397320724928743652898524743823) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-13461615938400711397320724928743652898524743823 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15982286699071127120459288085377907645925584765975 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082P06AtanDown ^ 2)) * q11EdgeS001G029082P06AtanH4)) = N3.frac (15982286699071127120459288085377907645925584765975) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15982286699071127120459288085377907645925584765975 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15982286699071127120459288085377907645925584765975 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082P06AtanDown ^ 2)) * q11EdgeS001G029082P06AtanH4)) = q11EdgeS001G029082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P06AtanDown ^ 2) 3 2 q11EdgeS001G029082P06AtanH4 q11EdgeS001G029082P06AtanH3 q11EdgeS001G029082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e416eb15a52b7c34 : q11EdgeS001G029082P06AtanH2 = N3.frac (135314636961927992923723439092057389618080808034463859766833263878014487877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G029082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P06AtanH2_exact : hsum (-q11EdgeS001G029082P06AtanDown ^ 2) 2 4 = q11EdgeS001G029082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G029082P06AtanDown = N3.frac (95746994619) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95746994619 : Int) * (95746994619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9167486978570814955161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P06AtanDown ^ 2) = (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) := pow_two q11EdgeS001G029082P06AtanDown
  have hBridge8 : (q11EdgeS001G029082P06AtanDown ^ 2) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P06AtanDown ^ 2)) = N3.frac (-9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P06AtanH2 = N3.frac (135314636961927992923723439092057389618080808034463859766833263878014487877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e416eb15a52b7c34
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P06AtanH3 = N3.frac (15982286699071127120459288085377907645925584765975) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7309941054c9cee6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9167486978570814955161 : Int) * (15982286699071127120459288085377907645925584765975 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-146517405201520090838093693029467220127090404991760001706082724303446975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P06AtanDown ^ 2)) * q11EdgeS001G029082P06AtanH3) = N3.frac (-146517405201520090838093693029467220127090404991760001706082724303446975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-146517405201520090838093693029467220127090404991760001706082724303446975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135314636961927992923723439092057389618080808034463859766833263878014487877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082P06AtanDown ^ 2)) * q11EdgeS001G029082P06AtanH3)) = N3.frac (135314636961927992923723439092057389618080808034463859766833263878014487877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135314636961927992923723439092057389618080808034463859766833263878014487877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135314636961927992923723439092057389618080808034463859766833263878014487877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082P06AtanDown ^ 2)) * q11EdgeS001G029082P06AtanH3)) = q11EdgeS001G029082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P06AtanDown ^ 2) 2 3 q11EdgeS001G029082P06AtanH3 q11EdgeS001G029082P06AtanH2 q11EdgeS001G029082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_41a6b67ef086f66b : q11EdgeS001G029082P06AtanH1 = N3.frac (818633523312474845796087474788193529573848464144070070290679631412891347866916926299108749071332169) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G029082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P06AtanH1_exact : hsum (-q11EdgeS001G029082P06AtanDown ^ 2) 1 5 = q11EdgeS001G029082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G029082P06AtanDown = N3.frac (95746994619) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95746994619 : Int) * (95746994619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9167486978570814955161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P06AtanDown ^ 2) = (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) := pow_two q11EdgeS001G029082P06AtanDown
  have hBridge8 : (q11EdgeS001G029082P06AtanDown ^ 2) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P06AtanDown ^ 2)) = N3.frac (-9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P06AtanH1 = N3.frac (818633523312474845796087474788193529573848464144070070290679631412891347866916926299108749071332169) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_41a6b67ef086f66b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P06AtanH2 = N3.frac (135314636961927992923723439092057389618080808034463859766833263878014487877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e416eb15a52b7c34
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9167486978570814955161 : Int) * (135314636961927992923723439092057389618080808034463859766833263878014487877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1240495172358511975331960695694678182730925654413748712977129199554415519543228486577218133083197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P06AtanDown ^ 2)) * q11EdgeS001G029082P06AtanH2) = N3.frac (-1240495172358511975331960695694678182730925654413748712977129199554415519543228486577218133083197) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1240495172358511975331960695694678182730925654413748712977129199554415519543228486577218133083197 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818633523312474845796087474788193529573848464144070070290679631412891347866916926299108749071332169 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082P06AtanDown ^ 2)) * q11EdgeS001G029082P06AtanH2)) = N3.frac (818633523312474845796087474788193529573848464144070070290679631412891347866916926299108749071332169) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818633523312474845796087474788193529573848464144070070290679631412891347866916926299108749071332169 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818633523312474845796087474788193529573848464144070070290679631412891347866916926299108749071332169 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082P06AtanDown ^ 2)) * q11EdgeS001G029082P06AtanH2)) = q11EdgeS001G029082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P06AtanDown ^ 2) 1 4 q11EdgeS001G029082P06AtanH2 q11EdgeS001G029082P06AtanH1 q11EdgeS001G029082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_14b3b59a603872e1 : q11EdgeS001G029082P06AtanH0 = N3.frac (991664599008396920073631850639238004433009206875270402798534533511761155281503861738858499603387050117924251024695027658357) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G029082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P06AtanH0_exact : hsum (-q11EdgeS001G029082P06AtanDown ^ 2) 0 6 = q11EdgeS001G029082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G029082P06AtanDown = N3.frac (95746994619) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95746994619 : Int) * (95746994619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9167486978570814955161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P06AtanDown ^ 2) = (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) := pow_two q11EdgeS001G029082P06AtanDown
  have hBridge8 : (q11EdgeS001G029082P06AtanDown ^ 2) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P06AtanDown ^ 2)) = N3.frac (-9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P06AtanH0 = N3.frac (991664599008396920073631850639238004433009206875270402798534533511761155281503861738858499603387050117924251024695027658357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_14b3b59a603872e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P06AtanH1 = N3.frac (818633523312474845796087474788193529573848464144070070290679631412891347866916926299108749071332169) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_41a6b67ef086f66b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9167486978570814955161 : Int) * (818633523312474845796087474788193529573848464144070070290679631412891347866916926299108749071332169 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2501604055062886943897030581921567183927523363980649641269318756388179194979998193554961409466014984898470184812757291403 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P06AtanDown ^ 2)) * q11EdgeS001G029082P06AtanH1) = N3.frac (-2501604055062886943897030581921567183927523363980649641269318756388179194979998193554961409466014984898470184812757291403) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2501604055062886943897030581921567183927523363980649641269318756388179194979998193554961409466014984898470184812757291403 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991664599008396920073631850639238004433009206875270402798534533511761155281503861738858499603387050117924251024695027658357 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082P06AtanDown ^ 2)) * q11EdgeS001G029082P06AtanH1)) = N3.frac (991664599008396920073631850639238004433009206875270402798534533511761155281503861738858499603387050117924251024695027658357) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991664599008396920073631850639238004433009206875270402798534533511761155281503861738858499603387050117924251024695027658357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991664599008396920073631850639238004433009206875270402798534533511761155281503861738858499603387050117924251024695027658357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082P06AtanDown ^ 2)) * q11EdgeS001G029082P06AtanH1)) = q11EdgeS001G029082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P06AtanDown ^ 2) 0 5 q11EdgeS001G029082P06AtanH1 q11EdgeS001G029082P06AtanH0 q11EdgeS001G029082P06AtanH1_exact hBridge33
theorem q11EdgeS001G029082P06AtanP0_exact : (q11EdgeS001G029082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G029082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G029082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9d2704b371d6d6a7 : q11EdgeS001G029082P06AtanP1 = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G029082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P06AtanP1_exact : (q11EdgeS001G029082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G029082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G029082P06AtanP1 = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9d2704b371d6d6a7
  have hBridge2 : q11EdgeS001G029082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082P06AtanDown = N3.frac (95746994619) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95746994619 : Int) * (95746994619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9167486978570814955161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P06AtanDown ^ 2) = (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) := pow_two q11EdgeS001G029082P06AtanDown
  have hBridge10 : (q11EdgeS001G029082P06AtanDown ^ 2) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9167486978570814955161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9167486978570814955161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P06AtanP0 * (q11EdgeS001G029082P06AtanDown ^ 2)) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9167486978570814955161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9167486978570814955161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P06AtanP0 * (q11EdgeS001G029082P06AtanDown ^ 2)) = q11EdgeS001G029082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P06AtanDown ^ 2) 0 q11EdgeS001G029082P06AtanP0 q11EdgeS001G029082P06AtanP1 q11EdgeS001G029082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e3c3653de7f23b80 : q11EdgeS001G029082P06AtanP2 = N3.frac (84042817502265449820898072499951454440535921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G029082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P06AtanP2_exact : (q11EdgeS001G029082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G029082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G029082P06AtanP2 = N3.frac (84042817502265449820898072499951454440535921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e3c3653de7f23b80
  have hBridge2 : q11EdgeS001G029082P06AtanP1 = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9d2704b371d6d6a7
  have hBridge3 : q11EdgeS001G029082P06AtanDown = N3.frac (95746994619) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95746994619 : Int) * (95746994619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9167486978570814955161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P06AtanDown ^ 2) = (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) := pow_two q11EdgeS001G029082P06AtanDown
  have hBridge10 : (q11EdgeS001G029082P06AtanDown ^ 2) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9167486978570814955161 : Int) * (9167486978570814955161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (84042817502265449820898072499951454440535921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P06AtanP1 * (q11EdgeS001G029082P06AtanDown ^ 2)) = N3.frac (84042817502265449820898072499951454440535921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84042817502265449820898072499951454440535921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (84042817502265449820898072499951454440535921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P06AtanP1 * (q11EdgeS001G029082P06AtanDown ^ 2)) = q11EdgeS001G029082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P06AtanDown ^ 2) 1 q11EdgeS001G029082P06AtanP1 q11EdgeS001G029082P06AtanP2 q11EdgeS001G029082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ffae8061e32d1a73 : q11EdgeS001G029082P06AtanP3 = N3.frac (770461435094421893836555270664040292950584447749887984086424838281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G029082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P06AtanP3_exact : (q11EdgeS001G029082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G029082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G029082P06AtanP3 = N3.frac (770461435094421893836555270664040292950584447749887984086424838281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ffae8061e32d1a73
  have hBridge2 : q11EdgeS001G029082P06AtanP2 = N3.frac (84042817502265449820898072499951454440535921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e3c3653de7f23b80
  have hBridge3 : q11EdgeS001G029082P06AtanDown = N3.frac (95746994619) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95746994619 : Int) * (95746994619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9167486978570814955161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P06AtanDown ^ 2) = (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) := pow_two q11EdgeS001G029082P06AtanDown
  have hBridge10 : (q11EdgeS001G029082P06AtanDown ^ 2) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84042817502265449820898072499951454440535921 : Int) * (9167486978570814955161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (770461435094421893836555270664040292950584447749887984086424838281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P06AtanP2 * (q11EdgeS001G029082P06AtanDown ^ 2)) = N3.frac (770461435094421893836555270664040292950584447749887984086424838281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (770461435094421893836555270664040292950584447749887984086424838281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (770461435094421893836555270664040292950584447749887984086424838281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P06AtanP2 * (q11EdgeS001G029082P06AtanDown ^ 2)) = q11EdgeS001G029082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P06AtanDown ^ 2) 2 q11EdgeS001G029082P06AtanP2 q11EdgeS001G029082P06AtanP3 q11EdgeS001G029082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4003b9f1e6187998 : q11EdgeS001G029082P06AtanP4 = N3.frac (7063195173719095821711421049321384797578580500752104661002067188495888680430165691318241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G029082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P06AtanP4_exact : (q11EdgeS001G029082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G029082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G029082P06AtanP4 = N3.frac (7063195173719095821711421049321384797578580500752104661002067188495888680430165691318241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4003b9f1e6187998
  have hBridge2 : q11EdgeS001G029082P06AtanP3 = N3.frac (770461435094421893836555270664040292950584447749887984086424838281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ffae8061e32d1a73
  have hBridge3 : q11EdgeS001G029082P06AtanDown = N3.frac (95746994619) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95746994619 : Int) * (95746994619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9167486978570814955161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P06AtanDown ^ 2) = (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) := pow_two q11EdgeS001G029082P06AtanDown
  have hBridge10 : (q11EdgeS001G029082P06AtanDown ^ 2) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (770461435094421893836555270664040292950584447749887984086424838281 : Int) * (9167486978570814955161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7063195173719095821711421049321384797578580500752104661002067188495888680430165691318241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P06AtanP3 * (q11EdgeS001G029082P06AtanDown ^ 2)) = N3.frac (7063195173719095821711421049321384797578580500752104661002067188495888680430165691318241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7063195173719095821711421049321384797578580500752104661002067188495888680430165691318241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7063195173719095821711421049321384797578580500752104661002067188495888680430165691318241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P06AtanP3 * (q11EdgeS001G029082P06AtanDown ^ 2)) = q11EdgeS001G029082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P06AtanDown ^ 2) 3 q11EdgeS001G029082P06AtanP3 q11EdgeS001G029082P06AtanP4 q11EdgeS001G029082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_456a8765b9f04290 : q11EdgeS001G029082P06AtanP5 = N3.frac (64751749782174036211853519430608558125278780505077883175740396930463404971910737445694934508647320303396391801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G029082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P06AtanP5_exact : (q11EdgeS001G029082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G029082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G029082P06AtanP5 = N3.frac (64751749782174036211853519430608558125278780505077883175740396930463404971910737445694934508647320303396391801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_456a8765b9f04290
  have hBridge2 : q11EdgeS001G029082P06AtanP4 = N3.frac (7063195173719095821711421049321384797578580500752104661002067188495888680430165691318241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4003b9f1e6187998
  have hBridge3 : q11EdgeS001G029082P06AtanDown = N3.frac (95746994619) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95746994619 : Int) * (95746994619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9167486978570814955161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P06AtanDown ^ 2) = (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) := pow_two q11EdgeS001G029082P06AtanDown
  have hBridge10 : (q11EdgeS001G029082P06AtanDown ^ 2) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7063195173719095821711421049321384797578580500752104661002067188495888680430165691318241 : Int) * (9167486978570814955161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (64751749782174036211853519430608558125278780505077883175740396930463404971910737445694934508647320303396391801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P06AtanP4 * (q11EdgeS001G029082P06AtanDown ^ 2)) = N3.frac (64751749782174036211853519430608558125278780505077883175740396930463404971910737445694934508647320303396391801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64751749782174036211853519430608558125278780505077883175740396930463404971910737445694934508647320303396391801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (64751749782174036211853519430608558125278780505077883175740396930463404971910737445694934508647320303396391801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P06AtanP4 * (q11EdgeS001G029082P06AtanDown ^ 2)) = q11EdgeS001G029082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P06AtanDown ^ 2) 4 q11EdgeS001G029082P06AtanP4 q11EdgeS001G029082P06AtanP5 q11EdgeS001G029082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_58cfc9d2c8349344 : q11EdgeS001G029082P06AtanP6 = N3.frac (593610822967756080650375552620941488219332179257245626204036167186347487542370951855777906328145934990019782713599483679897003034961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G029082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P06AtanP6_exact : (q11EdgeS001G029082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G029082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G029082P06AtanP6 = N3.frac (593610822967756080650375552620941488219332179257245626204036167186347487542370951855777906328145934990019782713599483679897003034961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_58cfc9d2c8349344
  have hBridge2 : q11EdgeS001G029082P06AtanP5 = N3.frac (64751749782174036211853519430608558125278780505077883175740396930463404971910737445694934508647320303396391801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_456a8765b9f04290
  have hBridge3 : q11EdgeS001G029082P06AtanDown = N3.frac (95746994619) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95746994619 : Int) * (95746994619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9167486978570814955161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P06AtanDown ^ 2) = (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanDown) := pow_two q11EdgeS001G029082P06AtanDown
  have hBridge10 : (q11EdgeS001G029082P06AtanDown ^ 2) = N3.frac (9167486978570814955161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64751749782174036211853519430608558125278780505077883175740396930463404971910737445694934508647320303396391801 : Int) * (9167486978570814955161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (593610822967756080650375552620941488219332179257245626204036167186347487542370951855777906328145934990019782713599483679897003034961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P06AtanP5 * (q11EdgeS001G029082P06AtanDown ^ 2)) = N3.frac (593610822967756080650375552620941488219332179257245626204036167186347487542370951855777906328145934990019782713599483679897003034961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (593610822967756080650375552620941488219332179257245626204036167186347487542370951855777906328145934990019782713599483679897003034961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (593610822967756080650375552620941488219332179257245626204036167186347487542370951855777906328145934990019782713599483679897003034961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P06AtanP5 * (q11EdgeS001G029082P06AtanDown ^ 2)) = q11EdgeS001G029082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P06AtanDown ^ 2) 5 q11EdgeS001G029082P06AtanP5 q11EdgeS001G029082P06AtanP6 q11EdgeS001G029082P06AtanP5_exact hBridge19
def q11EdgeS001G029082P06AtanSeries : QI := ⟨((1492220376776879507650179527615928245221087513466852140864026002662255304417853573709102859376072422175328619935611148955480197063587362844525835305629279842389 : Rat) / (5005 * 2 ^ 520)), ((1492220376792547623212760873639352832105506298182858697260609703393404852735726227161785973646792168769112567508928099579667557781595235575835081404489885814699 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G029082P06AtanShifted : QI := ⟨((1492220376776879507650179527615928245221087513466852140864026002662255304417853573709102859376072422175328619935611148955480197063587362844525835305629279842389 : Rat) / (5005 * 2 ^ 520)), ((1492220376792547623212760873639352832105506298182858697260609703393404852735726227161785973646792168769112567508928099579667557781595235575835081404489885814699 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G029082P06AtanPositive : QI := ⟨((486235332343819960868662744430058172087738911818120977504077286358282340104934355749344597158076903609811832189337190346243110398747514717427310340504270054223161129274468673 : Rat) / (95462799072265625 * 2 ^ 520)), ((486235332344118806458271454275521139787612451141250869644039816683679691508226456226291279579818063391190911532696058005684882493746709376994165484503504453599359564657170111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G029082P06AtanValue : QI := ⟨((1631602758145 : Rat) / 1099511627776), ((1631602758147 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_01ef2be9196d2ad9 : q11EdgeS001G029082P06AtanSeries.lo = N3.frac (1492220376776879507650179527615928245221087513466852140864026002662255304417853573709102859376072422175328619935611148955480197063587362844525835305629279842389) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8b1136feb8d3427 : q11EdgeS001G029082P06AtanSeries.hi = N3.frac (1492220376792547623212760873639352832105506298182858697260609703393404852735726227161785973646792168769112567508928099579667557781595235575835081404489885814699) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P06AtanSeries_exact : atser q11EdgeS001G029082P06AtanRatio = q11EdgeS001G029082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G029082P06AtanRatio q11EdgeS001G029082P06AtanDown q11EdgeS001G029082P06AtanUp q11EdgeS001G029082P06AtanH0 q11EdgeS001G029082P06AtanP6 q11EdgeS001G029082P06AtanSeries
    q11EdgeS001G029082P06AtanDown_exact q11EdgeS001G029082P06AtanUp_exact q11EdgeS001G029082P06AtanH0_exact q11EdgeS001G029082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P06AtanDown = N3.frac (95746994619) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G029082P06AtanUp = N3.frac (23936748655) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G029082P06AtanH0 = N3.frac (991664599008396920073631850639238004433009206875270402798534533511761155281503861738858499603387050117924251024695027658357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_14b3b59a603872e1
  have hBridge7 : q11EdgeS001G029082P06AtanP6 = N3.frac (593610822967756080650375552620941488219332179257245626204036167186347487542370951855777906328145934990019782713599483679897003034961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_58cfc9d2c8349344
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (95746994619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95746994619 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G029082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (95746994619 : Int) * (991664599008396920073631850639238004433009206875270402798534533511761155281503861738858499603387050117924251024695027658357 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (94948905025109772642106201886942132920707630676663973060921248521236270507951373680138204744727913521815176578311080049320763849380983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanH0) = N3.frac (94948905025109772642106201886942132920707630676663973060921248521236270507951373680138204744727913521815176578311080049320763849380983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (95746994619 : Int) * (593610822967756080650375552620941488219332179257245626204036167186347487542370951855777906328145934990019782713599483679897003034961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (56836452272473903064536038057126436019250250059117040388919136295672597259983561061837075261260074885736147954182558982020276668062637535874859 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanP6) = N3.frac (56836452272473903064536038057126436019250250059117040388919136295672597259983561061837075261260074885736147954182558982020276668062637535874859) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (56836452272473903064536038057126436019250250059117040388919136295672597259983561061837075261260074885736147954182558982020276668062637535874859 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (56836452272473903064536038057126436019250250059117040388919136295672597259983561061837075261260074885736147954182558982020276668062637535874859 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanP6) / (13 : Rat)) = N3.frac (56836452272473903064536038057126436019250250059117040388919136295672597259983561061837075261260074885736147954182558982020276668062637535874859) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((94948905025109772642106201886942132920707630676663973060921248521236270507951373680138204744727913521815176578311080049320763849380983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (56836452272473903064536038057126436019250250059117040388919136295672597259983561061837075261260074885736147954182558982020276668062637535874859 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1492220376776879507650179527615928245221087513466852140864026002662255304417853573709102859376072422175328619935611148955480197063587362844525835305629279842389 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanH0) - ((q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanP6) / (13 : Rat))) = N3.frac (1492220376776879507650179527615928245221087513466852140864026002662255304417853573709102859376072422175328619935611148955480197063587362844525835305629279842389) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((94948905025109772642106201886942132920707630676663973060921248521236270507951373680138204744727913521815176578311080049320763849380983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (56836452272473903064536038057126436019250250059117040388919136295672597259983561061837075261260074885736147954182558982020276668062637535874859 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1492220376776923271718429332521287937970391500822586963556571522783354772152801241608993046718090036723279790193273165789404917634003518457560243536531903483819 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanH0) + ((q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanP6) / (13 : Rat))) = N3.frac (1492220376776923271718429332521287937970391500822586963556571522783354772152801241608993046718090036723279790193273165789404917634003518457560243536531903483819) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23936748655 : Int) * 1099511627776 - (95746994619 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G029082P06AtanUp - q11EdgeS001G029082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1492220376776923271718429332521287937970391500822586963556571522783354772152801241608993046718090036723279790193273165789404917634003518457560243536531903483819 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1492220376792547623212760873639352832105506298182858697260609703393404852735726227161785973646792168769112567508928099579667557781595235575835081404489885814699 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanH0) + ((q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G029082P06AtanUp - q11EdgeS001G029082P06AtanDown)) = N3.frac (1492220376792547623212760873639352832105506298182858697260609703393404852735726227161785973646792168769112567508928099579667557781595235575835081404489885814699) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G029082P06AtanSeries.lo = N3.frac (1492220376776879507650179527615928245221087513466852140864026002662255304417853573709102859376072422175328619935611148955480197063587362844525835305629279842389) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01ef2be9196d2ad9
  have hBridge52 : q11EdgeS001G029082P06AtanSeries.hi = N3.frac (1492220376792547623212760873639352832105506298182858697260609703393404852735726227161785973646792168769112567508928099579667557781595235575835081404489885814699) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8b1136feb8d3427
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1492220376776879507650179527615928245221087513466852140864026002662255304417853573709102859376072422175328619935611148955480197063587362844525835305629279842389 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1492220376776879507650179527615928245221087513466852140864026002662255304417853573709102859376072422175328619935611148955480197063587362844525835305629279842389 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanH0) - ((q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanP6) / (13 : Rat))) = q11EdgeS001G029082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1492220376792547623212760873639352832105506298182858697260609703393404852735726227161785973646792168769112567508928099579667557781595235575835081404489885814699 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1492220376792547623212760873639352832105506298182858697260609703393404852735726227161785973646792168769112567508928099579667557781595235575835081404489885814699 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanH0) + ((q11EdgeS001G029082P06AtanDown * q11EdgeS001G029082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G029082P06AtanUp - q11EdgeS001G029082P06AtanDown)) = q11EdgeS001G029082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4d56693e720c346d : q11EdgeS001G029082P06AtanShifted.lo = N3.frac (1492220376776879507650179527615928245221087513466852140864026002662255304417853573709102859376072422175328619935611148955480197063587362844525835305629279842389) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7a62b41b2b87a1c : q11EdgeS001G029082P06AtanShifted.hi = N3.frac (1492220376792547623212760873639352832105506298182858697260609703393404852735726227161785973646792168769112567508928099579667557781595235575835081404489885814699) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P06AtanShifted_exact : atanS q11EdgeS001G029082P06AtanReduced = q11EdgeS001G029082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G029082P06AtanReduced q11EdgeS001G029082P06AtanRatio q11EdgeS001G029082P06AtanIndex q11EdgeS001G029082P06AtanSeries q11EdgeS001G029082P06AtanShifted
    q11EdgeS001G029082P06AtanIndex_exact q11EdgeS001G029082P06AtanRatio_exact q11EdgeS001G029082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P06AtanSeries.lo = N3.frac (1492220376776879507650179527615928245221087513466852140864026002662255304417853573709102859376072422175328619935611148955480197063587362844525835305629279842389) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01ef2be9196d2ad9
  have hBridge5 : q11EdgeS001G029082P06AtanSeries.hi = N3.frac (1492220376792547623212760873639352832105506298182858697260609703393404852735726227161785973646792168769112567508928099579667557781595235575835081404489885814699) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8b1136feb8d3427
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1492220376776879507650179527615928245221087513466852140864026002662255304417853573709102859376072422175328619935611148955480197063587362844525835305629279842389 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1492220376776879507650179527615928245221087513466852140864026002662255304417853573709102859376072422175328619935611148955480197063587362844525835305629279842389 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G029082P06AtanSeries.lo) = N3.frac (1492220376776879507650179527615928245221087513466852140864026002662255304417853573709102859376072422175328619935611148955480197063587362844525835305629279842389) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1492220376792547623212760873639352832105506298182858697260609703393404852735726227161785973646792168769112567508928099579667557781595235575835081404489885814699 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1492220376792547623212760873639352832105506298182858697260609703393404852735726227161785973646792168769112567508928099579667557781595235575835081404489885814699 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G029082P06AtanSeries.hi) = N3.frac (1492220376792547623212760873639352832105506298182858697260609703393404852735726227161785973646792168769112567508928099579667557781595235575835081404489885814699) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G029082P06AtanShifted.lo = N3.frac (1492220376776879507650179527615928245221087513466852140864026002662255304417853573709102859376072422175328619935611148955480197063587362844525835305629279842389) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d56693e720c346d
  have hBridge17 : q11EdgeS001G029082P06AtanShifted.hi = N3.frac (1492220376792547623212760873639352832105506298182858697260609703393404852735726227161785973646792168769112567508928099579667557781595235575835081404489885814699) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7a62b41b2b87a1c
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1492220376776879507650179527615928245221087513466852140864026002662255304417853573709102859376072422175328619935611148955480197063587362844525835305629279842389 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1492220376776879507650179527615928245221087513466852140864026002662255304417853573709102859376072422175328619935611148955480197063587362844525835305629279842389 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G029082P06AtanSeries.lo) = q11EdgeS001G029082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1492220376792547623212760873639352832105506298182858697260609703393404852735726227161785973646792168769112567508928099579667557781595235575835081404489885814699 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1492220376792547623212760873639352832105506298182858697260609703393404852735726227161785973646792168769112567508928099579667557781595235575835081404489885814699 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G029082P06AtanSeries.hi) = q11EdgeS001G029082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G029082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0e6606f8e49af46d : q11EdgeS001G029082P06AtanPositive.lo = N3.frac (486235332343819960868662744430058172087738911818120977504077286358282340104934355749344597158076903609811832189337190346243110398747514717427310340504270054223161129274468673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_38a904655a81f2e9 : q11EdgeS001G029082P06AtanPositive.hi = N3.frac (486235332344118806458271454275521139787612451141250869644039816683679691508226456226291279579818063391190911532696058005684882493746709376994165484503504453599359564657170111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P06AtanPositive_exact : atanP q11EdgeS001G029082P06AtanMagnitude = q11EdgeS001G029082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G029082P06AtanMagnitude q11EdgeS001G029082P06AtanReduced q11EdgeS001G029082P06AtanShifted q11EdgeS001G029082P06AtanPositive
    q11EdgeS001G029082P06AtanReduced_exact q11EdgeS001G029082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P06AtanMagnitude = N3.frac (5846356215998469163) (509108792500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (509108792500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 509108792499999999 rfl
  have hInt7 : (1 : Int) * 509108792500000000 < (5846356215998469163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5337247423498469162 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G029082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G029082P06AtanShifted.lo = N3.frac (1492220376776879507650179527615928245221087513466852140864026002662255304417853573709102859376072422175328619935611148955480197063587362844525835305629279842389) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d56693e720c346d
  have hBridge24 : q11EdgeS001G029082P06AtanShifted.hi = N3.frac (1492220376792547623212760873639352832105506298182858697260609703393404852735726227161785973646792168769112567508928099579667557781595235575835081404489885814699) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7a62b41b2b87a1c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1492220376792547623212760873639352832105506298182858697260609703393404852735726227161785973646792168769112567508928099579667557781595235575835081404489885814699 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (486235332343819960868662744430058172087738911818120977504077286358282340104934355749344597158076903609811832189337190346243110398747514717427310340504270054223161129274468673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082P06AtanShifted.hi) = N3.frac (486235332343819960868662744430058172087738911818120977504077286358282340104934355749344597158076903609811832189337190346243110398747514717427310340504270054223161129274468673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1492220376776879507650179527615928245221087513466852140864026002662255304417853573709102859376072422175328619935611148955480197063587362844525835305629279842389 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (486235332344118806458271454275521139787612451141250869644039816683679691508226456226291279579818063391190911532696058005684882493746709376994165484503504453599359564657170111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082P06AtanShifted.lo) = N3.frac (486235332344118806458271454275521139787612451141250869644039816683679691508226456226291279579818063391190911532696058005684882493746709376994165484503504453599359564657170111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G029082P06AtanPositive.lo = N3.frac (486235332343819960868662744430058172087738911818120977504077286358282340104934355749344597158076903609811832189337190346243110398747514717427310340504270054223161129274468673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e6606f8e49af46d
  have hBridge46 : q11EdgeS001G029082P06AtanPositive.hi = N3.frac (486235332344118806458271454275521139787612451141250869644039816683679691508226456226291279579818063391190911532696058005684882493746709376994165484503504453599359564657170111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38a904655a81f2e9
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (486235332343819960868662744430058172087738911818120977504077286358282340104934355749344597158076903609811832189337190346243110398747514717427310340504270054223161129274468673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (486235332343819960868662744430058172087738911818120977504077286358282340104934355749344597158076903609811832189337190346243110398747514717427310340504270054223161129274468673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082P06AtanShifted.hi) = q11EdgeS001G029082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (486235332344118806458271454275521139787612451141250869644039816683679691508226456226291279579818063391190911532696058005684882493746709376994165484503504453599359564657170111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (486235332344118806458271454275521139787612451141250869644039816683679691508226456226291279579818063391190911532696058005684882493746709376994165484503504453599359564657170111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082P06AtanShifted.lo) = q11EdgeS001G029082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G029082P06AtanValue_exact : atanI q11EdgeS001G029082P06AtanArgument = q11EdgeS001G029082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G029082P06AtanArgument q11EdgeS001G029082P06AtanMagnitude q11EdgeS001G029082P06AtanPositive q11EdgeS001G029082P06AtanValue
    q11EdgeS001G029082P06AtanMagnitude_exact q11EdgeS001G029082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P06AtanArgument = N3.frac (5846356215998469163) (509108792500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (509108792500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 509108792499999999 rfl
  have hInt7 : (0 : Int) * 509108792500000000 ≤ (5846356215998469163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5846356215998469163 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G029082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082P06AtanPositive.lo = N3.frac (486235332343819960868662744430058172087738911818120977504077286358282340104934355749344597158076903609811832189337190346243110398747514717427310340504270054223161129274468673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e6606f8e49af46d
  have hBridge10 : q11EdgeS001G029082P06AtanPositive.hi = N3.frac (486235332344118806458271454275521139787612451141250869644039816683679691508226456226291279579818063391190911532696058005684882493746709376994165484503504453599359564657170111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38a904655a81f2e9
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1631602758145 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (486235332343819960868662744430058172087738911818120977504077286358282340104934355749344597158076903609811832189337190346243110398747514717427310340504270054223161129274468673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 196569057728385551672724129715740249743656172816109044313826699716649618891511784719124367879403276199559460864241318022706366599505973812842071090900924408901416527748661248 rfl
  have hInt13 : (486235332343819960868662744430058172087738911818120977504077286358282340104934355749344597158076903609811832189337190346243110398747514717427310340504270054223161129274468673 : Int) * 1099511627776 < ((1631602758145 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 131097342122018249515596158936702425393229695992801741113450766229773374128596138224690968362419729931244296216927445085316280780737154031796114520795613191098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G029082P06AtanPositive.lo) = N3.frac (1631602758145) 1099511627776 := root129_rdn_cert (1631602758145 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1631602758147 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (486235332344118806458271454275521139787612451141250869644039816683679691508226456226291279579818063391190911532696058005684882493746709376994165484503504453599359564657170111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 197486858562332783576668865078963425131663257900707996611954029203001866481196613666857354999796092997521499340058606577261948768701916444000978435102007487319828135344603135 rfl
  have hInt17 : (486235332344118806458271454275521139787612451141250869644039816683679691508226456226291279579818063391190911532696058005684882493746709376994165484503504453599359564657170111 : Int) * 1099511627776 ≤ (1631602758147 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 130179541288071017611651423573479250005222610908202788815323436743421126538911309276957981242026913133282257741110156530760698611541211400637207176594530112680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G029082P06AtanPositive.hi) = N3.frac (1631602758147) 1099511627776 := root129_rup_cert (1631602758147 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G029082P06AtanValue.lo = N3.frac (1631602758145) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G029082P06AtanValue.hi = N3.frac (1631602758147) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1631602758145 : Int) * 1099511627776 = (1631602758145 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G029082P06AtanPositive.lo) = q11EdgeS001G029082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1631602758147 : Int) * 1099511627776 = (1631602758147 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G029082P06AtanPositive.hi) = q11EdgeS001G029082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G029082P06 : EV := ⟨⟨((-817092005245 : Rat) / 1099511627776), ((-408546002621 : Rat) / 549755813888)⟩, ⟨((746868922253 : Rat) / 2199023255552), ((746868922255 : Rat) / 2199023255552)⟩, ⟨((1631602758145 : Rat) / 1099511627776), ((1631602758147 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G029082P06AtU_exact : edge q11EdgeS001G029082P06U q11EdgeS001G029082Y = q11EdgeS001G029082P06 := by
  refine q11Edge082_exact q11EdgeS001G029082P06U q11EdgeS001G029082Y q11EdgeS001G029082P06LogArgument q11EdgeS001G029082P06AtanArgument q11EdgeS001G029082P06LogValue q11EdgeS001G029082P06AtanValue q11EdgeS001G029082P06
    q11EdgeS001G029082P06LogArgument_exact q11EdgeS001G029082P06AtanArgument_exact q11EdgeS001G029082P06LogValue_exact q11EdgeS001G029082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P06U = N3.frac (17539068647995407489) (12535586291083805000) := rfl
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
  have hInt18 : (0 : Int) * 12535586291083805000 ≤ (17539068647995407489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17539068647995407489 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G029082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2507117258216761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2507117258216760 rfl
  have hInt22 : (0 : Int) * 2507117258216761 ≤ (305465275500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305465275500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G029082P06LogValue.lo = N3.frac (746868922253) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G029082P06LogValue.hi = N3.frac (746868922255) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (746868922253 : Int) * (2199023255552 : Int) = (746868922253 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P06LogValue.lo) = N3.frac (746868922253) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (746868922255 : Int) * (2199023255552 : Int) = (746868922255 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P06LogValue.hi) = N3.frac (746868922255) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G029082P06AtanValue.lo = N3.frac (1631602758145) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G029082P06AtanValue.hi = N3.frac (1631602758147) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((746868922253 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1452154333299 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1452154333299) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (17539068647995407489 : Int) * (-1452154333299 : Int) * (27566045776072129981563535360000 : Int) = (-25469434539215164275002626676211 : Int) * 12535586291083805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P06LogValue.lo) - (1 : Rat))) = N3.frac (-25469434539215164275002626676211) (27566045776072129981563535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (305465275500000 : Int) * (1631602758145 : Int) * (86143893050225406192386048 : Int) = (15574937063228821685859375 : Int) * 2507117258216761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G029082Y * q11EdgeS001G029082P06AtanValue.lo) = N3.frac (15574937063228821685859375) (86143893050225406192386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-25469434539215164275002626676211 : Int) * 86143893050225406192386048 + (15574937063228821685859375 : Int) * 27566045776072129981563535360000) * (27566045776072129981563535360000 : Int) = (-20485454678981941335527626676211 : Int) * 27566045776072129981563535360000 * 86143893050225406192386048 := rfl
  have hBridge57 : ((q11EdgeS001G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P06AtanValue.lo)) = N3.frac (-20485454678981941335527626676211) (27566045776072129981563535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((746868922255 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1452154333297 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1452154333297) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (17539068647995407489 : Int) * (-1452154333297 : Int) * (27566045776072129981563535360000 : Int) = (-25469434539180086137706635861233 : Int) * 12535586291083805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P06LogValue.hi) - (1 : Rat))) = N3.frac (-25469434539180086137706635861233) (27566045776072129981563535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (305465275500000 : Int) * (1631602758147 : Int) * (86143893050225406192386048 : Int) = (15574937063247913265578125 : Int) * 2507117258216761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G029082Y * q11EdgeS001G029082P06AtanValue.hi) = N3.frac (15574937063247913265578125) (86143893050225406192386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-25469434539180086137706635861233 : Int) * 86143893050225406192386048 + (15574937063247913265578125 : Int) * 27566045776072129981563535360000) * (27566045776072129981563535360000 : Int) = (-20485454678940753892721635861233 : Int) * 27566045776072129981563535360000 * 86143893050225406192386048 := rfl
  have hBridge77 : ((q11EdgeS001G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P06AtanValue.hi)) = N3.frac (-20485454678940753892721635861233) (27566045776072129981563535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27566045776072129981563535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-817092005245 : Int) * 27566045776072129981563535360000 ≤ (-20485454678981941335527626676211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27329074059513801095065857163264 rfl
  have hInt80 : (-20485454678981941335527626676211 : Int) * 1099511627776 < ((-817092005245 : Int)+1) * 27566045776072129981563535360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236971716558328886497678196735 rfl
  have hBridge81 : (rdn ((q11EdgeS001G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P06AtanValue.lo))) = N3.frac (-817092005245) 1099511627776 := root129_rdn_cert (-817092005245 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27566045776072129981563535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-817092005242 : Int)-1) * 27566045776072129981563535360000 < (-20485454678940753892721635861233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17483054790915403072904408072191 rfl
  have hInt84 : (-20485454678940753892721635861233 : Int) * 1099511627776 ≤ (-817092005242 : Int) * 27566045776072129981563535360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10082990985156726908659127287808 rfl
  have hBridge85 : (rup ((q11EdgeS001G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P06AtanValue.hi))) = N3.frac (-817092005242) 1099511627776 := root129_rup_cert (-817092005242 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G029082P06.g.lo = N3.frac (-817092005245) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-817092005245 : Int) * 1099511627776 = (-817092005245 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P06AtanValue.lo))) = q11EdgeS001G029082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G029082P06.g.hi = N3.frac (-408546002621) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-817092005242 : Int) * 549755813888 = (-408546002621 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P06AtanValue.hi))) = q11EdgeS001G029082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G029082P06.l.lo = N3.frac (746868922253) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (746868922253 : Int) * 2199023255552 = (746868922253 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P06LogValue.lo) = q11EdgeS001G029082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G029082P06.l.hi = N3.frac (746868922255) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (746868922255 : Int) * 2199023255552 = (746868922255 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P06LogValue.hi) = q11EdgeS001G029082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G029082P06.a.lo = N3.frac (1631602758145) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1631602758145 : Int) * 1099511627776 = (1631602758145 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G029082P06AtanValue.lo = q11EdgeS001G029082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G029082P06.a.hi = N3.frac (1631602758147) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1631602758147 : Int) * 1099511627776 = (1631602758147 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G029082P06AtanValue.hi = q11EdgeS001G029082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G029082P06_exact : edge (q11EdgeS001G029082X - pinnedEdge 6) q11EdgeS001G029082Y = q11EdgeS001G029082P06 := by
  rw [q11EdgeS001G029082P06U_exact]
  exact q11EdgeS001G029082P06AtU_exact

end Li2Lean.P0.Q11Data
end
