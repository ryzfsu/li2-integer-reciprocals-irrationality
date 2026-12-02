/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G021.Coordinates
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
def q11EdgeS000G021082F04U : Rat := ((2158619704551542630941 : Rat) / 312584993459824045000)
def q11EdgeS000G021082F04LogArgument : Rat := ((4659778314566521471039840846673320130545481 : Rat) / 97709378136278240986551522360162025000000)
def q11EdgeS000G021082F04AtanArgument : Rat := ((2158619704551542630941 : Rat) / 11801935787500000000)
theorem q11EdgeS000G021082F04U_exact : q11EdgeS000G021082X + frequencyEdge 4 = q11EdgeS000G021082F04U := by
  have hBridge1 : q11EdgeS000G021082X = N3.frac (751987233982334428441) (312584993459824045000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751987233982334428441 : Int) * 2 + (9 : Int) * 312584993459824045000) * (312584993459824045000 : Int) = (2158619704551542630941 : Int) * 312584993459824045000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G021082X + frequencyEdge 4) = N3.frac (2158619704551542630941) (312584993459824045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G021082F04U = N3.frac (2158619704551542630941) (312584993459824045000) := rfl
  have hInt9 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2158619704551542630941 : Int) * 312584993459824045000 = (2158619704551542630941 : Int) * 312584993459824045000 := rfl
  have hBridge12 : (q11EdgeS000G021082X + frequencyEdge 4) = q11EdgeS000G021082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G021082F04LogArgument_exact : q11EdgeS000G021082F04U ^ 2 + q11EdgeS000G021082Y ^ 2 = q11EdgeS000G021082F04LogArgument := by
  have hBridge1 : q11EdgeS000G021082F04U = N3.frac (2158619704551542630941) (312584993459824045000) := rfl
  have hInt2 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2158619704551542630941 : Int) * (2158619704551542630941 : Int) * (97709378136278240986551522360162025000000 : Int) = (4659639028878189197794684596673320130545481 : Int) * 312584993459824045000 * 312584993459824045000 := rfl
  have hBridge6 : (q11EdgeS000G021082F04U * q11EdgeS000G021082F04U) = N3.frac (4659639028878189197794684596673320130545481) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F04U ^ 2) = (q11EdgeS000G021082F04U * q11EdgeS000G021082F04U) := pow_two q11EdgeS000G021082F04U
  have hBridge8 : (q11EdgeS000G021082F04U ^ 2) = N3.frac (4659639028878189197794684596673320130545481) (97709378136278240986551522360162025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
  have hInt10 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3908375125451129639462060894406481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2360387157500000 : Int) * (2360387157500000 : Int) * (3908375125451129639462060894406481 : Int) = (5571427533290929806250000000000 : Int) * 62516998691964809 * 62516998691964809 := rfl
  have hBridge14 : (q11EdgeS000G021082Y * q11EdgeS000G021082Y) = N3.frac (5571427533290929806250000000000) (3908375125451129639462060894406481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G021082Y ^ 2) = (q11EdgeS000G021082Y * q11EdgeS000G021082Y) := pow_two q11EdgeS000G021082Y
  have hBridge16 : (q11EdgeS000G021082Y ^ 2) = N3.frac (5571427533290929806250000000000) (3908375125451129639462060894406481) := hBridge15.trans hBridge14
  have hInt17 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3908375125451129639462060894406481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4659639028878189197794684596673320130545481 : Int) * 3908375125451129639462060894406481 + (5571427533290929806250000000000 : Int) * 97709378136278240986551522360162025000000) * (97709378136278240986551522360162025000000 : Int) = (4659778314566521471039840846673320130545481 : Int) * 97709378136278240986551522360162025000000 * 3908375125451129639462060894406481 := rfl
  have hBridge21 : ((q11EdgeS000G021082F04U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = N3.frac (4659778314566521471039840846673320130545481) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G021082F04LogArgument = N3.frac (4659778314566521471039840846673320130545481) (97709378136278240986551522360162025000000) := rfl
  have hInt23 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4659778314566521471039840846673320130545481 : Int) * 97709378136278240986551522360162025000000 = (4659778314566521471039840846673320130545481 : Int) * 97709378136278240986551522360162025000000 := rfl
  have hBridge26 : ((q11EdgeS000G021082F04U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = q11EdgeS000G021082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G021082F04AtanArgument_exact : q11EdgeS000G021082F04U / q11EdgeS000G021082Y = q11EdgeS000G021082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G021082F04U = N3.frac (2158619704551542630941) (312584993459824045000) := rfl
  have hBridge2 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2360387157500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2158619704551542630941 : Int) * 62516998691964809 * (11801935787500000000 : Int) = (2158619704551542630941 : Int) * 312584993459824045000 * (2360387157500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G021082F04U / q11EdgeS000G021082Y) = N3.frac (2158619704551542630941) (11801935787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G021082F04AtanArgument = N3.frac (2158619704551542630941) (11801935787500000000) := rfl
  have hInt10 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2158619704551542630941 : Int) * 11801935787500000000 = (2158619704551542630941 : Int) * 11801935787500000000 := rfl
  have hBridge13 : (q11EdgeS000G021082F04U / q11EdgeS000G021082Y) = q11EdgeS000G021082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G021082F04LogK : Int := 6
def q11EdgeS000G021082F04LogDown : Rat := ((819311138783 : Rat) / 1099511627776)
def q11EdgeS000G021082F04LogUp : Rat := ((25603473087 : Rat) / 34359738368)
def q11EdgeS000G021082F04LogY : Rat := ((-280200488993 : Rat) / 1918822766559)
theorem q11EdgeS000G021082F04LogK_exact : logRed q11EdgeS000G021082F04LogArgument = q11EdgeS000G021082F04LogK := by
  have hBridge1 : q11EdgeS000G021082F04LogArgument = N3.frac (4659778314566521471039840846673320130545481) (97709378136278240986551522360162025000000) := rfl
  have hInt2 : (97709378136278240986551522360162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10567748272198983001499519792722094652921 : Int) * 4659778314566521471039840846673320130545481 + (-503977869595172623199046708025821204946604 : Int) * 97709378136278240986551522360162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G021082F04LogArgument.num = (4659778314566521471039840846673320130545481 : Int) ∧ q11EdgeS000G021082F04LogArgument.den = (97709378136278240986551522360162025000000 : Nat) := N3.canonical hInt2 (10567748272198983001499519792722094652921) (-503977869595172623199046708025821204946604) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4659778314566521471039840846673320130545481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4659778314566521471039840846673320130545481 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4659778314566521471039840846673320130545481 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97709378136278240986551522360162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97709378136278240986551522360162025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97709378136278240986551522360162025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3126700100360903711569648715525184800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4659778314566521471039840846673320130545481 : Int) * 1 * (3126700100360903711569648715525184800000000 : Int) = (4659778314566521471039840846673320130545481 : Int) * 97709378136278240986551522360162025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G021082F04LogArgument / pow2z (5 : Int)) = N3.frac (4659778314566521471039840846673320130545481) (3126700100360903711569648715525184800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3126700100360903711569648715525184800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3126700100360903711569648715525184799999999 rfl
  have hInt41 : (4 : Int) * 3126700100360903711569648715525184800000000 < (4659778314566521471039840846673320130545481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1472534542255949566840927677919221191636442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G021082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G021082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G021082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4659778314566521471039840846673320130545481 : Int) - (Nat.log2 97709378136278240986551522360162025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G021082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G021082F04LogDown_exact : rdn (q11EdgeS000G021082F04LogArgument / pow2z q11EdgeS000G021082F04LogK) = q11EdgeS000G021082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G021082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G021082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F04LogArgument = N3.frac (4659778314566521471039840846673320130545481) (97709378136278240986551522360162025000000) := rfl
  have hInt10 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6253400200721807423139297431050369600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4659778314566521471039840846673320130545481 : Int) * 1 * (6253400200721807423139297431050369600000000 : Int) = (4659778314566521471039840846673320130545481 : Int) * 97709378136278240986551522360162025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F04LogArgument / pow2z q11EdgeS000G021082F04LogK) = N3.frac (4659778314566521471039840846673320130545481) (6253400200721807423139297431050369600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6253400200721807423139297431050369600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819311138783 : Int) * 6253400200721807423139297431050369600000000 ≤ (4659778314566521471039840846673320130545481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5116976022788929601331510437366436310880256 rfl
  have hInt18 : (4659778314566521471039840846673320130545481 : Int) * 1099511627776 < ((819311138783 : Int)+1) * 6253400200721807423139297431050369600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1136424177932877821807786993683933289119743 rfl
  have hBridge19 : (rdn (q11EdgeS000G021082F04LogArgument / pow2z q11EdgeS000G021082F04LogK)) = N3.frac (819311138783) 1099511627776 := root129_rdn_cert (819311138783 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082F04LogDown = N3.frac (819311138783) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819311138783 : Int) * 1099511627776 = (819311138783 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G021082F04LogArgument / pow2z q11EdgeS000G021082F04LogK)) = q11EdgeS000G021082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082F04LogUp_exact : rup (q11EdgeS000G021082F04LogArgument / pow2z q11EdgeS000G021082F04LogK) = q11EdgeS000G021082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G021082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G021082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F04LogArgument = N3.frac (4659778314566521471039840846673320130545481) (97709378136278240986551522360162025000000) := rfl
  have hInt10 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6253400200721807423139297431050369600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4659778314566521471039840846673320130545481 : Int) * 1 * (6253400200721807423139297431050369600000000 : Int) = (4659778314566521471039840846673320130545481 : Int) * 97709378136278240986551522360162025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F04LogArgument / pow2z q11EdgeS000G021082F04LogK) = N3.frac (4659778314566521471039840846673320130545481) (6253400200721807423139297431050369600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6253400200721807423139297431050369600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819311138784 : Int)-1) * 6253400200721807423139297431050369600000000 < (4659778314566521471039840846673320130545481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5116976022788929601331510437366436310880255 rfl
  have hInt18 : (4659778314566521471039840846673320130545481 : Int) * 1099511627776 ≤ (819311138784 : Int) * 6253400200721807423139297431050369600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1136424177932877821807786993683933289119744 rfl
  have hBridge19 : (rup (q11EdgeS000G021082F04LogArgument / pow2z q11EdgeS000G021082F04LogK)) = N3.frac (819311138784) 1099511627776 := root129_rup_cert (819311138784 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082F04LogUp = N3.frac (25603473087) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819311138784 : Int) * 34359738368 = (25603473087 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G021082F04LogArgument / pow2z q11EdgeS000G021082F04LogK)) = q11EdgeS000G021082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082F04LogY_exact : logCoordinate q11EdgeS000G021082F04LogDown = q11EdgeS000G021082F04LogY := by
  have hBridge1 : q11EdgeS000G021082F04LogDown = N3.frac (819311138783) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((819311138783 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280200488993 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G021082F04LogDown - (1 : Rat)) = N3.frac (-280200488993) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((819311138783 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918822766559 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G021082F04LogDown + (1 : Rat)) = N3.frac (1918822766559) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280200488993 : Int) * 1099511627776 * (1918822766559 : Int) = (-280200488993 : Int) * 1099511627776 * (1918822766559 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G021082F04LogDown - (1 : Rat)) / (q11EdgeS000G021082F04LogDown + (1 : Rat))) = N3.frac (-280200488993) (1918822766559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G021082F04LogDown = ((q11EdgeS000G021082F04LogDown - (1 : Rat)) / (q11EdgeS000G021082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G021082F04LogDown = N3.frac (-280200488993) (1918822766559) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G021082F04LogY = N3.frac (-280200488993) (1918822766559) := rfl
  have hInt23 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280200488993 : Int) * 1918822766559 = (-280200488993 : Int) * 1918822766559 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G021082F04LogDown = q11EdgeS000G021082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G021082F04LogH0 : Rat := ((87458890876133149509636261702289974463424151297497728098954092237418818895552484889282366711588762544418286010828934091550724 : Rat) / 86833658945955603949515180807182689882929751166640509660438709311769524416532036539986098468223661053413590517416122463554795)
def q11EdgeS000G021082F04LogH1 : Rat := ((7963488758252372374994075546187929261989174509709131301142644940112391751841459525369642091502844121 : Rat) / 23584049413747832800602420117406208346862842898778724417401653208856484309417172700517528390788081195)
def q11EdgeS000G021082F04LogH2 : Rat := ((1300929095380383002845036862360326924711684733107276269719832618876328666144 : Rat) / 6405435328900252606014809293024877421675140320006064639584103877655617695595)
def q11EdgeS000G021082F04LogH3 : Rat := ((50545012830131153948769074606438936980622875446845 : Rat) / 347943654907762628072522293620496327763044953871599)
def q11EdgeS000G021082F04LogH4 : Rat := ((1526196286311249167521916 : Rat) / 13500229634705493565235097)
def q11EdgeS000G021082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082F04LogP1 : Rat := ((78512314031916314154049 : Rat) / 3681880809465134608700481)
def q11EdgeS000G021082F04LogP2 : Rat := ((6164183454646243358189330027951948534503094401 : Rat) / 13556246295107634859968401050149207575183569631361)
def q11EdgeS000G021082F04LogP3 : Rat := ((483964307141528633100255709549376431960198049397964228665625103379649 : Rat) / 49912483082339630696219293192401642246819275220826477711044965280433384641)
def q11EdgeS000G021082F04LogP4 : Rat := ((37997157662534495348033757593297340036990693263533684895572845717392346765244220244317548801 : Rat) / 183771813613619476368330546369399026079450723886587462992740154874206371242211735328708013434712321)
def q11EdgeS000G021082F04LogP5 : Rat := ((2983244774721143555514746788880006220165799448059469934733277616095723968697689216982008554016338001659913589245249 : Rat) / 676625913864589121684533876419605375711140918181614360990431501130671618830119765246644923129015540675950055979865889326401)
def q11EdgeS000G021082F04LogP6 : Rat := ((234221450586979862698075385976941290407487593252012659644952570728699012907928410602317389721138933863988497460463188641112418601827363201 : Rat) / 2491255967444839841482462054665303881001942038381900937764148946757311891881785943377994255936793883192079258291295927568596926425648351207054698881)
theorem q11EdgeS000G021082F04LogH6_exact : hsum (q11EdgeS000G021082F04LogY ^ 2) 6 0 = q11EdgeS000G021082F04LogH6 := by
  have hBridge1 : q11EdgeS000G021082F04LogY = N3.frac (-280200488993) (1918822766559) := rfl
  have hInt2 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280200488993 : Int) * (-280200488993 : Int) * (3681880809465134608700481 : Int) = (78512314031916314154049 : Int) * 1918822766559 * 1918822766559 := rfl
  have hBridge6 : (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) = N3.frac (78512314031916314154049) (3681880809465134608700481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F04LogY ^ 2) = (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) := pow_two q11EdgeS000G021082F04LogY
  have hBridge8 : (q11EdgeS000G021082F04LogY ^ 2) = N3.frac (78512314031916314154049) (3681880809465134608700481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G021082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G021082F04LogH5_exact : hsum (q11EdgeS000G021082F04LogY ^ 2) 5 1 = q11EdgeS000G021082F04LogH5 := by
  have hBridge1 : q11EdgeS000G021082F04LogY = N3.frac (-280200488993) (1918822766559) := rfl
  have hInt2 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280200488993 : Int) * (-280200488993 : Int) * (3681880809465134608700481 : Int) = (78512314031916314154049 : Int) * 1918822766559 * 1918822766559 := rfl
  have hBridge6 : (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) = N3.frac (78512314031916314154049) (3681880809465134608700481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F04LogY ^ 2) = (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) := pow_two q11EdgeS000G021082F04LogY
  have hBridge8 : (q11EdgeS000G021082F04LogY ^ 2) = N3.frac (78512314031916314154049) (3681880809465134608700481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78512314031916314154049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3681880809465134608700481 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G021082F04LogY ^ 2) * q11EdgeS000G021082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082F04LogY ^ 2) * q11EdgeS000G021082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082F04LogY ^ 2) * q11EdgeS000G021082F04LogH6)) = q11EdgeS000G021082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F04LogY ^ 2) 5 0 q11EdgeS000G021082F04LogH6 q11EdgeS000G021082F04LogH5 q11EdgeS000G021082F04LogH6_exact hBridge32
theorem q11EdgeS000G021082F04LogH4_exact : hsum (q11EdgeS000G021082F04LogY ^ 2) 4 2 = q11EdgeS000G021082F04LogH4 := by
  have hBridge1 : q11EdgeS000G021082F04LogY = N3.frac (-280200488993) (1918822766559) := rfl
  have hInt2 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280200488993 : Int) * (-280200488993 : Int) * (3681880809465134608700481 : Int) = (78512314031916314154049 : Int) * 1918822766559 * 1918822766559 := rfl
  have hBridge6 : (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) = N3.frac (78512314031916314154049) (3681880809465134608700481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F04LogY ^ 2) = (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) := pow_two q11EdgeS000G021082F04LogY
  have hBridge8 : (q11EdgeS000G021082F04LogY ^ 2) = N3.frac (78512314031916314154049) (3681880809465134608700481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F04LogH4 = N3.frac (1526196286311249167521916) (13500229634705493565235097) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40500688904116480695705291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78512314031916314154049 : Int) * (1 : Int) * (40500688904116480695705291 : Int) = (78512314031916314154049 : Int) * 3681880809465134608700481 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G021082F04LogY ^ 2) * q11EdgeS000G021082F04LogH5) = N3.frac (78512314031916314154049) (40500688904116480695705291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40500688904116480695705291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13500229634705493565235097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40500688904116480695705291 + (78512314031916314154049 : Int) * 9) * (13500229634705493565235097 : Int) = (1526196286311249167521916 : Int) * 9 * 40500688904116480695705291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082F04LogY ^ 2) * q11EdgeS000G021082F04LogH5)) = N3.frac (1526196286311249167521916) (13500229634705493565235097) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13500229634705493565235097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13500229634705493565235097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1526196286311249167521916 : Int) * 13500229634705493565235097 = (1526196286311249167521916 : Int) * 13500229634705493565235097 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082F04LogY ^ 2) * q11EdgeS000G021082F04LogH5)) = q11EdgeS000G021082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F04LogY ^ 2) 4 1 q11EdgeS000G021082F04LogH5 q11EdgeS000G021082F04LogH4 q11EdgeS000G021082F04LogH5_exact hBridge32
theorem q11EdgeS000G021082F04LogH3_exact : hsum (q11EdgeS000G021082F04LogY ^ 2) 3 3 = q11EdgeS000G021082F04LogH3 := by
  have hBridge1 : q11EdgeS000G021082F04LogY = N3.frac (-280200488993) (1918822766559) := rfl
  have hInt2 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280200488993 : Int) * (-280200488993 : Int) * (3681880809465134608700481 : Int) = (78512314031916314154049 : Int) * 1918822766559 * 1918822766559 := rfl
  have hBridge6 : (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) = N3.frac (78512314031916314154049) (3681880809465134608700481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F04LogY ^ 2) = (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) := pow_two q11EdgeS000G021082F04LogY
  have hBridge8 : (q11EdgeS000G021082F04LogY ^ 2) = N3.frac (78512314031916314154049) (3681880809465134608700481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F04LogH3 = N3.frac (50545012830131153948769074606438936980622875446845) (347943654907762628072522293620496327763044953871599) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F04LogH4 = N3.frac (1526196286311249167521916) (13500229634705493565235097) := rfl
  have hInt19 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13500229634705493565235097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49706236415394661153217470517213761109006421981657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78512314031916314154049 : Int) * (1526196286311249167521916 : Int) * (49706236415394661153217470517213761109006421981657 : Int) = (119825202105213256507372012746453695945207637884 : Int) * 3681880809465134608700481 * 13500229634705493565235097 := rfl
  have hBridge23 : ((q11EdgeS000G021082F04LogY ^ 2) * q11EdgeS000G021082F04LogH4) = N3.frac (119825202105213256507372012746453695945207637884) (49706236415394661153217470517213761109006421981657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49706236415394661153217470517213761109006421981657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (347943654907762628072522293620496327763044953871599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49706236415394661153217470517213761109006421981657 + (119825202105213256507372012746453695945207637884 : Int) * 7) * (347943654907762628072522293620496327763044953871599 : Int) = (50545012830131153948769074606438936980622875446845 : Int) * 7 * 49706236415394661153217470517213761109006421981657 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082F04LogY ^ 2) * q11EdgeS000G021082F04LogH4)) = N3.frac (50545012830131153948769074606438936980622875446845) (347943654907762628072522293620496327763044953871599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (347943654907762628072522293620496327763044953871599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (347943654907762628072522293620496327763044953871599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50545012830131153948769074606438936980622875446845 : Int) * 347943654907762628072522293620496327763044953871599 = (50545012830131153948769074606438936980622875446845 : Int) * 347943654907762628072522293620496327763044953871599 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082F04LogY ^ 2) * q11EdgeS000G021082F04LogH4)) = q11EdgeS000G021082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F04LogY ^ 2) 3 2 q11EdgeS000G021082F04LogH4 q11EdgeS000G021082F04LogH3 q11EdgeS000G021082F04LogH4_exact hBridge32
theorem q11EdgeS000G021082F04LogH2_exact : hsum (q11EdgeS000G021082F04LogY ^ 2) 2 4 = q11EdgeS000G021082F04LogH2 := by
  have hBridge1 : q11EdgeS000G021082F04LogY = N3.frac (-280200488993) (1918822766559) := rfl
  have hInt2 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280200488993 : Int) * (-280200488993 : Int) * (3681880809465134608700481 : Int) = (78512314031916314154049 : Int) * 1918822766559 * 1918822766559 := rfl
  have hBridge6 : (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) = N3.frac (78512314031916314154049) (3681880809465134608700481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F04LogY ^ 2) = (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) := pow_two q11EdgeS000G021082F04LogY
  have hBridge8 : (q11EdgeS000G021082F04LogY ^ 2) = N3.frac (78512314031916314154049) (3681880809465134608700481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F04LogH2 = N3.frac (1300929095380383002845036862360326924711684733107276269719832618876328666144) (6405435328900252606014809293024877421675140320006064639584103877655617695595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F04LogH3 = N3.frac (50545012830131153948769074606438936980622875446845) (347943654907762628072522293620496327763044953871599) := rfl
  have hInt19 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (347943654907762628072522293620496327763044953871599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1281087065780050521202961858604975484335028064001212927916820775531123539119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78512314031916314154049 : Int) * (50545012830131153948769074606438936980622875446845 : Int) * (1281087065780050521202961858604975484335028064001212927916820775531123539119 : Int) = (3968405920066496328415000751070288075331333821212668360602368669041025405 : Int) * 3681880809465134608700481 * 347943654907762628072522293620496327763044953871599 := rfl
  have hBridge23 : ((q11EdgeS000G021082F04LogY ^ 2) * q11EdgeS000G021082F04LogH3) = N3.frac (3968405920066496328415000751070288075331333821212668360602368669041025405) (1281087065780050521202961858604975484335028064001212927916820775531123539119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1281087065780050521202961858604975484335028064001212927916820775531123539119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6405435328900252606014809293024877421675140320006064639584103877655617695595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1281087065780050521202961858604975484335028064001212927916820775531123539119 + (3968405920066496328415000751070288075331333821212668360602368669041025405 : Int) * 5) * (6405435328900252606014809293024877421675140320006064639584103877655617695595 : Int) = (1300929095380383002845036862360326924711684733107276269719832618876328666144 : Int) * 5 * 1281087065780050521202961858604975484335028064001212927916820775531123539119 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082F04LogY ^ 2) * q11EdgeS000G021082F04LogH3)) = N3.frac (1300929095380383002845036862360326924711684733107276269719832618876328666144) (6405435328900252606014809293024877421675140320006064639584103877655617695595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6405435328900252606014809293024877421675140320006064639584103877655617695595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6405435328900252606014809293024877421675140320006064639584103877655617695595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1300929095380383002845036862360326924711684733107276269719832618876328666144 : Int) * 6405435328900252606014809293024877421675140320006064639584103877655617695595 = (1300929095380383002845036862360326924711684733107276269719832618876328666144 : Int) * 6405435328900252606014809293024877421675140320006064639584103877655617695595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082F04LogY ^ 2) * q11EdgeS000G021082F04LogH3)) = q11EdgeS000G021082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F04LogY ^ 2) 2 3 q11EdgeS000G021082F04LogH3 q11EdgeS000G021082F04LogH2 q11EdgeS000G021082F04LogH3_exact hBridge32
theorem q11EdgeS000G021082F04LogH1_exact : hsum (q11EdgeS000G021082F04LogY ^ 2) 1 5 = q11EdgeS000G021082F04LogH1 := by
  have hBridge1 : q11EdgeS000G021082F04LogY = N3.frac (-280200488993) (1918822766559) := rfl
  have hInt2 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280200488993 : Int) * (-280200488993 : Int) * (3681880809465134608700481 : Int) = (78512314031916314154049 : Int) * 1918822766559 * 1918822766559 := rfl
  have hBridge6 : (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) = N3.frac (78512314031916314154049) (3681880809465134608700481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F04LogY ^ 2) = (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) := pow_two q11EdgeS000G021082F04LogY
  have hBridge8 : (q11EdgeS000G021082F04LogY ^ 2) = N3.frac (78512314031916314154049) (3681880809465134608700481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F04LogH1 = N3.frac (7963488758252372374994075546187929261989174509709131301142644940112391751841459525369642091502844121) (23584049413747832800602420117406208346862842898778724417401653208856484309417172700517528390788081195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F04LogH2 = N3.frac (1300929095380383002845036862360326924711684733107276269719832618876328666144) (6405435328900252606014809293024877421675140320006064639584103877655617695595) := rfl
  have hInt19 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6405435328900252606014809293024877421675140320006064639584103877655617695595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23584049413747832800602420117406208346862842898778724417401653208856484309417172700517528390788081195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78512314031916314154049 : Int) * (1300929095380383002845036862360326924711684733107276269719832618876328666144 : Int) * (23584049413747832800602420117406208346862842898778724417401653208856484309417172700517528390788081195 : Int) = (102138953669761441459935507052526479701560210116223162008760537160230315369068625197132627906817056 : Int) * 3681880809465134608700481 * 6405435328900252606014809293024877421675140320006064639584103877655617695595 := rfl
  have hBridge23 : ((q11EdgeS000G021082F04LogY ^ 2) * q11EdgeS000G021082F04LogH2) = N3.frac (102138953669761441459935507052526479701560210116223162008760537160230315369068625197132627906817056) (23584049413747832800602420117406208346862842898778724417401653208856484309417172700517528390788081195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23584049413747832800602420117406208346862842898778724417401653208856484309417172700517528390788081195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23584049413747832800602420117406208346862842898778724417401653208856484309417172700517528390788081195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23584049413747832800602420117406208346862842898778724417401653208856484309417172700517528390788081195 + (102138953669761441459935507052526479701560210116223162008760537160230315369068625197132627906817056 : Int) * 3) * (23584049413747832800602420117406208346862842898778724417401653208856484309417172700517528390788081195 : Int) = (7963488758252372374994075546187929261989174509709131301142644940112391751841459525369642091502844121 : Int) * 3 * 23584049413747832800602420117406208346862842898778724417401653208856484309417172700517528390788081195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082F04LogY ^ 2) * q11EdgeS000G021082F04LogH2)) = N3.frac (7963488758252372374994075546187929261989174509709131301142644940112391751841459525369642091502844121) (23584049413747832800602420117406208346862842898778724417401653208856484309417172700517528390788081195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23584049413747832800602420117406208346862842898778724417401653208856484309417172700517528390788081195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23584049413747832800602420117406208346862842898778724417401653208856484309417172700517528390788081195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7963488758252372374994075546187929261989174509709131301142644940112391751841459525369642091502844121 : Int) * 23584049413747832800602420117406208346862842898778724417401653208856484309417172700517528390788081195 = (7963488758252372374994075546187929261989174509709131301142644940112391751841459525369642091502844121 : Int) * 23584049413747832800602420117406208346862842898778724417401653208856484309417172700517528390788081195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082F04LogY ^ 2) * q11EdgeS000G021082F04LogH2)) = q11EdgeS000G021082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F04LogY ^ 2) 1 4 q11EdgeS000G021082F04LogH2 q11EdgeS000G021082F04LogH1 q11EdgeS000G021082F04LogH2_exact hBridge32
theorem q11EdgeS000G021082F04LogH0_exact : hsum (q11EdgeS000G021082F04LogY ^ 2) 0 6 = q11EdgeS000G021082F04LogH0 := by
  have hBridge1 : q11EdgeS000G021082F04LogY = N3.frac (-280200488993) (1918822766559) := rfl
  have hInt2 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280200488993 : Int) * (-280200488993 : Int) * (3681880809465134608700481 : Int) = (78512314031916314154049 : Int) * 1918822766559 * 1918822766559 := rfl
  have hBridge6 : (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) = N3.frac (78512314031916314154049) (3681880809465134608700481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F04LogY ^ 2) = (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) := pow_two q11EdgeS000G021082F04LogY
  have hBridge8 : (q11EdgeS000G021082F04LogY ^ 2) = N3.frac (78512314031916314154049) (3681880809465134608700481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F04LogH0 = N3.frac (87458890876133149509636261702289974463424151297497728098954092237418818895552484889282366711588762544418286010828934091550724) (86833658945955603949515180807182689882929751166640509660438709311769524416532036539986098468223661053413590517416122463554795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F04LogH1 = N3.frac (7963488758252372374994075546187929261989174509709131301142644940112391751841459525369642091502844121) (23584049413747832800602420117406208346862842898778724417401653208856484309417172700517528390788081195) := rfl
  have hInt19 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23584049413747832800602420117406208346862842898778724417401653208856484309417172700517528390788081195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86833658945955603949515180807182689882929751166640509660438709311769524416532036539986098468223661053413590517416122463554795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78512314031916314154049 : Int) * (7963488758252372374994075546187929261989174509709131301142644940112391751841459525369642091502844121 : Int) * (86833658945955603949515180807182689882929751166640509660438709311769524416532036539986098468223661053413590517416122463554795 : Int) = (625231930177545560121080895107284580494400130857218438515382925649294479020448349296268243365101491004695493412811627995929 : Int) * 3681880809465134608700481 * 23584049413747832800602420117406208346862842898778724417401653208856484309417172700517528390788081195 := rfl
  have hBridge23 : ((q11EdgeS000G021082F04LogY ^ 2) * q11EdgeS000G021082F04LogH1) = N3.frac (625231930177545560121080895107284580494400130857218438515382925649294479020448349296268243365101491004695493412811627995929) (86833658945955603949515180807182689882929751166640509660438709311769524416532036539986098468223661053413590517416122463554795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86833658945955603949515180807182689882929751166640509660438709311769524416532036539986098468223661053413590517416122463554795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86833658945955603949515180807182689882929751166640509660438709311769524416532036539986098468223661053413590517416122463554795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86833658945955603949515180807182689882929751166640509660438709311769524416532036539986098468223661053413590517416122463554795 + (625231930177545560121080895107284580494400130857218438515382925649294479020448349296268243365101491004695493412811627995929 : Int) * 1) * (86833658945955603949515180807182689882929751166640509660438709311769524416532036539986098468223661053413590517416122463554795 : Int) = (87458890876133149509636261702289974463424151297497728098954092237418818895552484889282366711588762544418286010828934091550724 : Int) * 1 * 86833658945955603949515180807182689882929751166640509660438709311769524416532036539986098468223661053413590517416122463554795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082F04LogY ^ 2) * q11EdgeS000G021082F04LogH1)) = N3.frac (87458890876133149509636261702289974463424151297497728098954092237418818895552484889282366711588762544418286010828934091550724) (86833658945955603949515180807182689882929751166640509660438709311769524416532036539986098468223661053413590517416122463554795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86833658945955603949515180807182689882929751166640509660438709311769524416532036539986098468223661053413590517416122463554795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86833658945955603949515180807182689882929751166640509660438709311769524416532036539986098468223661053413590517416122463554795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87458890876133149509636261702289974463424151297497728098954092237418818895552484889282366711588762544418286010828934091550724 : Int) * 86833658945955603949515180807182689882929751166640509660438709311769524416532036539986098468223661053413590517416122463554795 = (87458890876133149509636261702289974463424151297497728098954092237418818895552484889282366711588762544418286010828934091550724 : Int) * 86833658945955603949515180807182689882929751166640509660438709311769524416532036539986098468223661053413590517416122463554795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082F04LogY ^ 2) * q11EdgeS000G021082F04LogH1)) = q11EdgeS000G021082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F04LogY ^ 2) 0 5 q11EdgeS000G021082F04LogH1 q11EdgeS000G021082F04LogH0 q11EdgeS000G021082F04LogH1_exact hBridge32
theorem q11EdgeS000G021082F04LogP0_exact : (q11EdgeS000G021082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G021082F04LogP0 := by
  have hBridge1 : q11EdgeS000G021082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G021082F04LogP1_exact : (q11EdgeS000G021082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G021082F04LogP1 := by
  have hBridge1 : q11EdgeS000G021082F04LogP1 = N3.frac (78512314031916314154049) (3681880809465134608700481) := rfl
  have hBridge2 : q11EdgeS000G021082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082F04LogY = N3.frac (-280200488993) (1918822766559) := rfl
  have hInt4 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280200488993 : Int) * (-280200488993 : Int) * (3681880809465134608700481 : Int) = (78512314031916314154049 : Int) * 1918822766559 * 1918822766559 := rfl
  have hBridge8 : (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) = N3.frac (78512314031916314154049) (3681880809465134608700481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F04LogY ^ 2) = (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) := pow_two q11EdgeS000G021082F04LogY
  have hBridge10 : (q11EdgeS000G021082F04LogY ^ 2) = N3.frac (78512314031916314154049) (3681880809465134608700481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78512314031916314154049 : Int) * (3681880809465134608700481 : Int) = (78512314031916314154049 : Int) * 1 * 3681880809465134608700481 := rfl
  have hBridge15 : (q11EdgeS000G021082F04LogP0 * (q11EdgeS000G021082F04LogY ^ 2)) = N3.frac (78512314031916314154049) (3681880809465134608700481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78512314031916314154049 : Int) * 3681880809465134608700481 = (78512314031916314154049 : Int) * 3681880809465134608700481 := rfl
  have hBridge19 : (q11EdgeS000G021082F04LogP0 * (q11EdgeS000G021082F04LogY ^ 2)) = q11EdgeS000G021082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F04LogY ^ 2) 0 q11EdgeS000G021082F04LogP0 q11EdgeS000G021082F04LogP1 q11EdgeS000G021082F04LogP0_exact hBridge19
theorem q11EdgeS000G021082F04LogP2_exact : (q11EdgeS000G021082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G021082F04LogP2 := by
  have hBridge1 : q11EdgeS000G021082F04LogP2 = N3.frac (6164183454646243358189330027951948534503094401) (13556246295107634859968401050149207575183569631361) := rfl
  have hBridge2 : q11EdgeS000G021082F04LogP1 = N3.frac (78512314031916314154049) (3681880809465134608700481) := rfl
  have hBridge3 : q11EdgeS000G021082F04LogY = N3.frac (-280200488993) (1918822766559) := rfl
  have hInt4 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280200488993 : Int) * (-280200488993 : Int) * (3681880809465134608700481 : Int) = (78512314031916314154049 : Int) * 1918822766559 * 1918822766559 := rfl
  have hBridge8 : (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) = N3.frac (78512314031916314154049) (3681880809465134608700481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F04LogY ^ 2) = (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) := pow_two q11EdgeS000G021082F04LogY
  have hBridge10 : (q11EdgeS000G021082F04LogY ^ 2) = N3.frac (78512314031916314154049) (3681880809465134608700481) := hBridge9.trans hBridge8
  have hInt11 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13556246295107634859968401050149207575183569631361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78512314031916314154049 : Int) * (78512314031916314154049 : Int) * (13556246295107634859968401050149207575183569631361 : Int) = (6164183454646243358189330027951948534503094401 : Int) * 3681880809465134608700481 * 3681880809465134608700481 := rfl
  have hBridge15 : (q11EdgeS000G021082F04LogP1 * (q11EdgeS000G021082F04LogY ^ 2)) = N3.frac (6164183454646243358189330027951948534503094401) (13556246295107634859968401050149207575183569631361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13556246295107634859968401050149207575183569631361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13556246295107634859968401050149207575183569631361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6164183454646243358189330027951948534503094401 : Int) * 13556246295107634859968401050149207575183569631361 = (6164183454646243358189330027951948534503094401 : Int) * 13556246295107634859968401050149207575183569631361 := rfl
  have hBridge19 : (q11EdgeS000G021082F04LogP1 * (q11EdgeS000G021082F04LogY ^ 2)) = q11EdgeS000G021082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F04LogY ^ 2) 1 q11EdgeS000G021082F04LogP1 q11EdgeS000G021082F04LogP2 q11EdgeS000G021082F04LogP1_exact hBridge19
theorem q11EdgeS000G021082F04LogP3_exact : (q11EdgeS000G021082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G021082F04LogP3 := by
  have hBridge1 : q11EdgeS000G021082F04LogP3 = N3.frac (483964307141528633100255709549376431960198049397964228665625103379649) (49912483082339630696219293192401642246819275220826477711044965280433384641) := rfl
  have hBridge2 : q11EdgeS000G021082F04LogP2 = N3.frac (6164183454646243358189330027951948534503094401) (13556246295107634859968401050149207575183569631361) := rfl
  have hBridge3 : q11EdgeS000G021082F04LogY = N3.frac (-280200488993) (1918822766559) := rfl
  have hInt4 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280200488993 : Int) * (-280200488993 : Int) * (3681880809465134608700481 : Int) = (78512314031916314154049 : Int) * 1918822766559 * 1918822766559 := rfl
  have hBridge8 : (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) = N3.frac (78512314031916314154049) (3681880809465134608700481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F04LogY ^ 2) = (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) := pow_two q11EdgeS000G021082F04LogY
  have hBridge10 : (q11EdgeS000G021082F04LogY ^ 2) = N3.frac (78512314031916314154049) (3681880809465134608700481) := hBridge9.trans hBridge8
  have hInt11 : (13556246295107634859968401050149207575183569631361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49912483082339630696219293192401642246819275220826477711044965280433384641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6164183454646243358189330027951948534503094401 : Int) * (78512314031916314154049 : Int) * (49912483082339630696219293192401642246819275220826477711044965280433384641 : Int) = (483964307141528633100255709549376431960198049397964228665625103379649 : Int) * 13556246295107634859968401050149207575183569631361 * 3681880809465134608700481 := rfl
  have hBridge15 : (q11EdgeS000G021082F04LogP2 * (q11EdgeS000G021082F04LogY ^ 2)) = N3.frac (483964307141528633100255709549376431960198049397964228665625103379649) (49912483082339630696219293192401642246819275220826477711044965280433384641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49912483082339630696219293192401642246819275220826477711044965280433384641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49912483082339630696219293192401642246819275220826477711044965280433384641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (483964307141528633100255709549376431960198049397964228665625103379649 : Int) * 49912483082339630696219293192401642246819275220826477711044965280433384641 = (483964307141528633100255709549376431960198049397964228665625103379649 : Int) * 49912483082339630696219293192401642246819275220826477711044965280433384641 := rfl
  have hBridge19 : (q11EdgeS000G021082F04LogP2 * (q11EdgeS000G021082F04LogY ^ 2)) = q11EdgeS000G021082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F04LogY ^ 2) 2 q11EdgeS000G021082F04LogP2 q11EdgeS000G021082F04LogP3 q11EdgeS000G021082F04LogP2_exact hBridge19
theorem q11EdgeS000G021082F04LogP4_exact : (q11EdgeS000G021082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G021082F04LogP4 := by
  have hBridge1 : q11EdgeS000G021082F04LogP4 = N3.frac (37997157662534495348033757593297340036990693263533684895572845717392346765244220244317548801) (183771813613619476368330546369399026079450723886587462992740154874206371242211735328708013434712321) := rfl
  have hBridge2 : q11EdgeS000G021082F04LogP3 = N3.frac (483964307141528633100255709549376431960198049397964228665625103379649) (49912483082339630696219293192401642246819275220826477711044965280433384641) := rfl
  have hBridge3 : q11EdgeS000G021082F04LogY = N3.frac (-280200488993) (1918822766559) := rfl
  have hInt4 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280200488993 : Int) * (-280200488993 : Int) * (3681880809465134608700481 : Int) = (78512314031916314154049 : Int) * 1918822766559 * 1918822766559 := rfl
  have hBridge8 : (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) = N3.frac (78512314031916314154049) (3681880809465134608700481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F04LogY ^ 2) = (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) := pow_two q11EdgeS000G021082F04LogY
  have hBridge10 : (q11EdgeS000G021082F04LogY ^ 2) = N3.frac (78512314031916314154049) (3681880809465134608700481) := hBridge9.trans hBridge8
  have hInt11 : (49912483082339630696219293192401642246819275220826477711044965280433384641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183771813613619476368330546369399026079450723886587462992740154874206371242211735328708013434712321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (483964307141528633100255709549376431960198049397964228665625103379649 : Int) * (78512314031916314154049 : Int) * (183771813613619476368330546369399026079450723886587462992740154874206371242211735328708013434712321 : Int) = (37997157662534495348033757593297340036990693263533684895572845717392346765244220244317548801 : Int) * 49912483082339630696219293192401642246819275220826477711044965280433384641 * 3681880809465134608700481 := rfl
  have hBridge15 : (q11EdgeS000G021082F04LogP3 * (q11EdgeS000G021082F04LogY ^ 2)) = N3.frac (37997157662534495348033757593297340036990693263533684895572845717392346765244220244317548801) (183771813613619476368330546369399026079450723886587462992740154874206371242211735328708013434712321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183771813613619476368330546369399026079450723886587462992740154874206371242211735328708013434712321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183771813613619476368330546369399026079450723886587462992740154874206371242211735328708013434712321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37997157662534495348033757593297340036990693263533684895572845717392346765244220244317548801 : Int) * 183771813613619476368330546369399026079450723886587462992740154874206371242211735328708013434712321 = (37997157662534495348033757593297340036990693263533684895572845717392346765244220244317548801 : Int) * 183771813613619476368330546369399026079450723886587462992740154874206371242211735328708013434712321 := rfl
  have hBridge19 : (q11EdgeS000G021082F04LogP3 * (q11EdgeS000G021082F04LogY ^ 2)) = q11EdgeS000G021082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F04LogY ^ 2) 3 q11EdgeS000G021082F04LogP3 q11EdgeS000G021082F04LogP4 q11EdgeS000G021082F04LogP3_exact hBridge19
theorem q11EdgeS000G021082F04LogP5_exact : (q11EdgeS000G021082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G021082F04LogP5 := by
  have hBridge1 : q11EdgeS000G021082F04LogP5 = N3.frac (2983244774721143555514746788880006220165799448059469934733277616095723968697689216982008554016338001659913589245249) (676625913864589121684533876419605375711140918181614360990431501130671618830119765246644923129015540675950055979865889326401) := rfl
  have hBridge2 : q11EdgeS000G021082F04LogP4 = N3.frac (37997157662534495348033757593297340036990693263533684895572845717392346765244220244317548801) (183771813613619476368330546369399026079450723886587462992740154874206371242211735328708013434712321) := rfl
  have hBridge3 : q11EdgeS000G021082F04LogY = N3.frac (-280200488993) (1918822766559) := rfl
  have hInt4 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280200488993 : Int) * (-280200488993 : Int) * (3681880809465134608700481 : Int) = (78512314031916314154049 : Int) * 1918822766559 * 1918822766559 := rfl
  have hBridge8 : (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) = N3.frac (78512314031916314154049) (3681880809465134608700481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F04LogY ^ 2) = (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) := pow_two q11EdgeS000G021082F04LogY
  have hBridge10 : (q11EdgeS000G021082F04LogY ^ 2) = N3.frac (78512314031916314154049) (3681880809465134608700481) := hBridge9.trans hBridge8
  have hInt11 : (183771813613619476368330546369399026079450723886587462992740154874206371242211735328708013434712321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (676625913864589121684533876419605375711140918181614360990431501130671618830119765246644923129015540675950055979865889326401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37997157662534495348033757593297340036990693263533684895572845717392346765244220244317548801 : Int) * (78512314031916314154049 : Int) * (676625913864589121684533876419605375711140918181614360990431501130671618830119765246644923129015540675950055979865889326401 : Int) = (2983244774721143555514746788880006220165799448059469934733277616095723968697689216982008554016338001659913589245249 : Int) * 183771813613619476368330546369399026079450723886587462992740154874206371242211735328708013434712321 * 3681880809465134608700481 := rfl
  have hBridge15 : (q11EdgeS000G021082F04LogP4 * (q11EdgeS000G021082F04LogY ^ 2)) = N3.frac (2983244774721143555514746788880006220165799448059469934733277616095723968697689216982008554016338001659913589245249) (676625913864589121684533876419605375711140918181614360990431501130671618830119765246644923129015540675950055979865889326401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (676625913864589121684533876419605375711140918181614360990431501130671618830119765246644923129015540675950055979865889326401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (676625913864589121684533876419605375711140918181614360990431501130671618830119765246644923129015540675950055979865889326401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2983244774721143555514746788880006220165799448059469934733277616095723968697689216982008554016338001659913589245249 : Int) * 676625913864589121684533876419605375711140918181614360990431501130671618830119765246644923129015540675950055979865889326401 = (2983244774721143555514746788880006220165799448059469934733277616095723968697689216982008554016338001659913589245249 : Int) * 676625913864589121684533876419605375711140918181614360990431501130671618830119765246644923129015540675950055979865889326401 := rfl
  have hBridge19 : (q11EdgeS000G021082F04LogP4 * (q11EdgeS000G021082F04LogY ^ 2)) = q11EdgeS000G021082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F04LogY ^ 2) 4 q11EdgeS000G021082F04LogP4 q11EdgeS000G021082F04LogP5 q11EdgeS000G021082F04LogP4_exact hBridge19
theorem q11EdgeS000G021082F04LogP6_exact : (q11EdgeS000G021082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G021082F04LogP6 := by
  have hBridge1 : q11EdgeS000G021082F04LogP6 = N3.frac (234221450586979862698075385976941290407487593252012659644952570728699012907928410602317389721138933863988497460463188641112418601827363201) (2491255967444839841482462054665303881001942038381900937764148946757311891881785943377994255936793883192079258291295927568596926425648351207054698881) := rfl
  have hBridge2 : q11EdgeS000G021082F04LogP5 = N3.frac (2983244774721143555514746788880006220165799448059469934733277616095723968697689216982008554016338001659913589245249) (676625913864589121684533876419605375711140918181614360990431501130671618830119765246644923129015540675950055979865889326401) := rfl
  have hBridge3 : q11EdgeS000G021082F04LogY = N3.frac (-280200488993) (1918822766559) := rfl
  have hInt4 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280200488993 : Int) * (-280200488993 : Int) * (3681880809465134608700481 : Int) = (78512314031916314154049 : Int) * 1918822766559 * 1918822766559 := rfl
  have hBridge8 : (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) = N3.frac (78512314031916314154049) (3681880809465134608700481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F04LogY ^ 2) = (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) := pow_two q11EdgeS000G021082F04LogY
  have hBridge10 : (q11EdgeS000G021082F04LogY ^ 2) = N3.frac (78512314031916314154049) (3681880809465134608700481) := hBridge9.trans hBridge8
  have hInt11 : (676625913864589121684533876419605375711140918181614360990431501130671618830119765246644923129015540675950055979865889326401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2491255967444839841482462054665303881001942038381900937764148946757311891881785943377994255936793883192079258291295927568596926425648351207054698881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2983244774721143555514746788880006220165799448059469934733277616095723968697689216982008554016338001659913589245249 : Int) * (78512314031916314154049 : Int) * (2491255967444839841482462054665303881001942038381900937764148946757311891881785943377994255936793883192079258291295927568596926425648351207054698881 : Int) = (234221450586979862698075385976941290407487593252012659644952570728699012907928410602317389721138933863988497460463188641112418601827363201 : Int) * 676625913864589121684533876419605375711140918181614360990431501130671618830119765246644923129015540675950055979865889326401 * 3681880809465134608700481 := rfl
  have hBridge15 : (q11EdgeS000G021082F04LogP5 * (q11EdgeS000G021082F04LogY ^ 2)) = N3.frac (234221450586979862698075385976941290407487593252012659644952570728699012907928410602317389721138933863988497460463188641112418601827363201) (2491255967444839841482462054665303881001942038381900937764148946757311891881785943377994255936793883192079258291295927568596926425648351207054698881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2491255967444839841482462054665303881001942038381900937764148946757311891881785943377994255936793883192079258291295927568596926425648351207054698881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2491255967444839841482462054665303881001942038381900937764148946757311891881785943377994255936793883192079258291295927568596926425648351207054698881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (234221450586979862698075385976941290407487593252012659644952570728699012907928410602317389721138933863988497460463188641112418601827363201 : Int) * 2491255967444839841482462054665303881001942038381900937764148946757311891881785943377994255936793883192079258291295927568596926425648351207054698881 = (234221450586979862698075385976941290407487593252012659644952570728699012907928410602317389721138933863988497460463188641112418601827363201 : Int) * 2491255967444839841482462054665303881001942038381900937764148946757311891881785943377994255936793883192079258291295927568596926425648351207054698881 := rfl
  have hBridge19 : (q11EdgeS000G021082F04LogP5 * (q11EdgeS000G021082F04LogY ^ 2)) = q11EdgeS000G021082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F04LogY ^ 2) 5 q11EdgeS000G021082F04LogP5 q11EdgeS000G021082F04LogP6 q11EdgeS000G021082F04LogP5_exact hBridge19
def q11EdgeS000G021082F04LogPositive : QI := ⟨((2124655373413 : Rat) / 549755813888), ((2124655373445 : Rat) / 549755813888)⟩
theorem q11EdgeS000G021082F04LogPositive_exact : logPos q11EdgeS000G021082F04LogArgument q11EdgeS000G021082F04LogK = q11EdgeS000G021082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G021082F04LogArgument q11EdgeS000G021082F04LogK q11EdgeS000G021082F04LogDown q11EdgeS000G021082F04LogUp q11EdgeS000G021082F04LogY q11EdgeS000G021082F04LogH0 q11EdgeS000G021082F04LogP6 q11EdgeS000G021082F04LogPositive
    q11EdgeS000G021082F04LogDown_exact q11EdgeS000G021082F04LogUp_exact q11EdgeS000G021082F04LogY_exact q11EdgeS000G021082F04LogH0_exact q11EdgeS000G021082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F04LogDown = N3.frac (819311138783) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G021082F04LogUp = N3.frac (25603473087) (34359738368) := rfl
  have hBridge6 : q11EdgeS000G021082F04LogY = N3.frac (-280200488993) (1918822766559) := rfl
  have hBridge7 : q11EdgeS000G021082F04LogH0 = N3.frac (87458890876133149509636261702289974463424151297497728098954092237418818895552484889282366711588762544418286010828934091550724) (86833658945955603949515180807182689882929751166640509660438709311769524416532036539986098468223661053413590517416122463554795) := rfl
  have hBridge8 : q11EdgeS000G021082F04LogP6 = N3.frac (234221450586979862698075385976941290407487593252012659644952570728699012907928410602317389721138933863988497460463188641112418601827363201) (2491255967444839841482462054665303881001942038381900937764148946757311891881785943377994255936793883192079258291295927568596926425648351207054698881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (819311138783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 819311138782 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G021082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918822766559 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918822766558 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280200488993 : Int) * 1 < (0 : Int) * 1918822766559 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280200488992 rfl
  have hBridge16 : q11EdgeS000G021082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G021082F04LogY) = N3.frac (280200488993) (1918822766559) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280200488993) (1918822766559))
  have hInt18 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (86833658945955603949515180807182689882929751166640509660438709311769524416532036539986098468223661053413590517416122463554795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (166618401689119191834398426203207387739698604961822600576444769875264793700713702630110603490197517452894566027477972377748558391590100405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280200488993 : Int) * (87458890876133149509636261702289974463424151297497728098954092237418818895552484889282366711588762544418286010828934091550724 : Int) * (166618401689119191834398426203207387739698604961822600576444769875264793700713702630110603490197517452894566027477972377748558391590100405 : Int) = (-24506023990277934685577258694546169432532929986724878830633492936783178506674314458873162617439516664869766622965198625725481094463180932 : Int) * 1918822766559 * 86833658945955603949515180807182689882929751166640509660438709311769524416532036539986098468223661053413590517416122463554795 := rfl
  have hBridge22 : (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogH0) = N3.frac (-24506023990277934685577258694546169432532929986724878830633492936783178506674314458873162617439516664869766622965198625725481094463180932) (166618401689119191834398426203207387739698604961822600576444769875264793700713702630110603490197517452894566027477972377748558391590100405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (166618401689119191834398426203207387739698604961822600576444769875264793700713702630110603490197517452894566027477972377748558391590100405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166618401689119191834398426203207387739698604961822600576444769875264793700713702630110603490197517452894566027477972377748558391590100405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-24506023990277934685577258694546169432532929986724878830633492936783178506674314458873162617439516664869766622965198625725481094463180932 : Int) * (166618401689119191834398426203207387739698604961822600576444769875264793700713702630110603490197517452894566027477972377748558391590100405 : Int) = (-49012047980555869371154517389092338865065859973449757661266985873566357013348628917746325234879033329739533245930397251450962188926361864 : Int) * 1 * 166618401689119191834398426203207387739698604961822600576444769875264793700713702630110603490197517452894566027477972377748558391590100405 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogH0)) = N3.frac (-49012047980555869371154517389092338865065859973449757661266985873566357013348628917746325234879033329739533245930397251450962188926361864) (166618401689119191834398426203207387739698604961822600576444769875264793700713702630110603490197517452894566027477972377748558391590100405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2491255967444839841482462054665303881001942038381900937764148946757311891881785943377994255936793883192079258291295927568596926425648351207054698881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4780278667659125622862044851611617885732586142939722921194080761863011196342638796454400664057049549187174212390105190846545232614006744478397564344881101520479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280200488993 : Int) * (234221450586979862698075385976941290407487593252012659644952570728699012907928410602317389721138933863988497460463188641112418601827363201 : Int) * (4780278667659125622862044851611617885732586142939722921194080761863011196342638796454400664057049549187174212390105190846545232614006744478397564344881101520479 : Int) = (65628964987121544407044723470716164594630443857794634313942188082473881755517959537406618258850481177580263941749124141515702875716936532288013746593 : Int) * 1918822766559 * 2491255967444839841482462054665303881001942038381900937764148946757311891881785943377994255936793883192079258291295927568596926425648351207054698881 := rfl
  have hBridge32 : ((-q11EdgeS000G021082F04LogY) * q11EdgeS000G021082F04LogP6) = N3.frac (65628964987121544407044723470716164594630443857794634313942188082473881755517959537406618258850481177580263941749124141515702875716936532288013746593) (4780278667659125622862044851611617885732586142939722921194080761863011196342638796454400664057049549187174212390105190846545232614006744478397564344881101520479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918822766559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280200488993 : Int) * (-280200488993 : Int) * (3681880809465134608700481 : Int) = (78512314031916314154049 : Int) * 1918822766559 * 1918822766559 := rfl
  have hBridge37 : (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) = N3.frac (78512314031916314154049) (3681880809465134608700481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G021082F04LogY ^ 2) = (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogY) := pow_two q11EdgeS000G021082F04LogY
  have hBridge39 : (q11EdgeS000G021082F04LogY ^ 2) = N3.frac (78512314031916314154049) (3681880809465134608700481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3681880809465134608700481 - (78512314031916314154049 : Int) * 1) * (3681880809465134608700481 : Int) = (3603368495433218294546432 : Int) * 1 * 3681880809465134608700481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G021082F04LogY ^ 2)) = N3.frac (3603368495433218294546432) (3681880809465134608700481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4780278667659125622862044851611617885732586142939722921194080761863011196342638796454400664057049549187174212390105190846545232614006744478397564344881101520479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3681880809465134608700481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4678344151215654701109702135422069328942635973403184428903243894557847047838432911349909212228490865048441589354118824043432536307931206620356010224229902450688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3603368495433218294546432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (65628964987121544407044723470716164594630443857794634313942188082473881755517959537406618258850481177580263941749124141515702875716936532288013746593 : Int) * 3681880809465134608700481 * (4678344151215654701109702135422069328942635973403184428903243894557847047838432911349909212228490865048441589354118824043432536307931206620356010224229902450688 : Int) = (65628964987121544407044723470716164594630443857794634313942188082473881755517959537406618258850481177580263941749124141515702875716936532288013746593 : Int) * 4780278667659125622862044851611617885732586142939722921194080761863011196342638796454400664057049549187174212390105190846545232614006744478397564344881101520479 * (3603368495433218294546432 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G021082F04LogY) * q11EdgeS000G021082F04LogP6) / ((1 : Rat) - (q11EdgeS000G021082F04LogY ^ 2))) = N3.frac (65628964987121544407044723470716164594630443857794634313942188082473881755517959537406618258850481177580263941749124141515702875716936532288013746593) (4678344151215654701109702135422069328942635973403184428903243894557847047838432911349909212228490865048441589354118824043432536307931206620356010224229902450688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4678344151215654701109702135422069328942635973403184428903243894557847047838432911349909212228490865048441589354118824043432536307931206620356010224229902450688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2339172075607827350554851067711034664471317986701592214451621947278923523919216455674954606114245432524220794677059412021716268153965603310178005112114951225344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (65628964987121544407044723470716164594630443857794634313942188082473881755517959537406618258850481177580263941749124141515702875716936532288013746593 : Int) * (2339172075607827350554851067711034664471317986701592214451621947278923523919216455674954606114245432524220794677059412021716268153965603310178005112114951225344 : Int) = (65628964987121544407044723470716164594630443857794634313942188082473881755517959537406618258850481177580263941749124141515702875716936532288013746593 : Int) * 1 * 4678344151215654701109702135422069328942635973403184428903243894557847047838432911349909212228490865048441589354118824043432536307931206620356010224229902450688 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G021082F04LogY) * q11EdgeS000G021082F04LogP6) / ((1 : Rat) - (q11EdgeS000G021082F04LogY ^ 2)))) = N3.frac (65628964987121544407044723470716164594630443857794634313942188082473881755517959537406618258850481177580263941749124141515702875716936532288013746593) (2339172075607827350554851067711034664471317986701592214451621947278923523919216455674954606114245432524220794677059412021716268153965603310178005112114951225344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G021082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G021082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G021082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G021082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((25603473087 : Int) * 1099511627776 - (819311138783 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G021082F04LogUp - q11EdgeS000G021082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819311138783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (819311138783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (819311138783 : Int) = (1 : Int) * 1099511627776 * (819311138783 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G021082F04LogUp - q11EdgeS000G021082F04LogDown) / q11EdgeS000G021082F04LogDown) = N3.frac (1) (819311138783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (166618401689119191834398426203207387739698604961822600576444769875264793700713702630110603490197517452894566027477972377748558391590100405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2339172075607827350554851067711034664471317986701592214451621947278923523919216455674954606114245432524220794677059412021716268153965603310178005112114951225344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (900581249109013529963617661068748345821457424880113002563874449702385556708898335434857523353984491521825005950667873628360763239276757274418531968164256221757440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-49012047980555869371154517389092338865065859973449757661266985873566357013348628917746325234879033329739533245930397251450962188926361864 : Int) * 2339172075607827350554851067711034664471317986701592214451621947278923523919216455674954606114245432524220794677059412021716268153965603310178005112114951225344 - (65628964987121544407044723470716164594630443857794634313942188082473881755517959537406618258850481177580263941749124141515702875716936532288013746593 : Int) * 166618401689119191834398426203207387739698604961822600576444769875264793700713702630110603490197517452894566027477972377748558391590100405) * (900581249109013529963617661068748345821457424880113002563874449702385556708898335434857523353984491521825005950667873628360763239276757274418531968164256221757440 : Int) = (-264912704409961613696618734656043980773461221007873660167327128190105755858031498075327656315736294794023112394290902242034620733987951473286687108683109965542177 : Int) * 166618401689119191834398426203207387739698604961822600576444769875264793700713702630110603490197517452894566027477972377748558391590100405 * 2339172075607827350554851067711034664471317986701592214451621947278923523919216455674954606114245432524220794677059412021716268153965603310178005112114951225344 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082F04LogY) * q11EdgeS000G021082F04LogP6) / ((1 : Rat) - (q11EdgeS000G021082F04LogY ^ 2))))) = N3.frac (-264912704409961613696618734656043980773461221007873660167327128190105755858031498075327656315736294794023112394290902242034620733987951473286687108683109965542177) (900581249109013529963617661068748345821457424880113002563874449702385556708898335434857523353984491521825005950667873628360763239276757274418531968164256221757440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G021082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (900581249109013529963617661068748345821457424880113002563874449702385556708898335434857523353984491521825005950667873628360763239276757274418531968164256221757440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (85886120711232522007333532435297808248658888328563022858035511942137294455423196357236625991247605468924046130244052279316021274497676589433530041519570944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-264912704409961613696618734656043980773461221007873660167327128190105755858031498075327656315736294794023112394290902242034620733987951473286687108683109965542177 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 900581249109013529963617661068748345821457424880113002563874449702385556708898335434857523353984491521825005950667873628360763239276757274418531968164256221757440) * (85886120711232522007333532435297808248658888328563022858035511942137294455423196357236625991247605468924046130244052279316021274497676589433530041519570944000000000000000000000 : Int) = (331926290292781573170195902933755110103639939186650916629589881517865956291641576699375249058290478186515927689064724834821767621758430292479904240424962679476300310282232537263 : Int) * 900581249109013529963617661068748345821457424880113002563874449702385556708898335434857523353984491521825005950667873628360763239276757274418531968164256221757440 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082F04LogY) * q11EdgeS000G021082F04LogP6) / ((1 : Rat) - (q11EdgeS000G021082F04LogY ^ 2))))) + ((q11EdgeS000G021082F04LogK : Rat) * L2.lo)) = N3.frac (331926290292781573170195902933755110103639939186650916629589881517865956291641576699375249058290478186515927689064724834821767621758430292479904240424962679476300310282232537263) (85886120711232522007333532435297808248658888328563022858035511942137294455423196357236625991247605468924046130244052279316021274497676589433530041519570944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (166618401689119191834398426203207387739698604961822600576444769875264793700713702630110603490197517452894566027477972377748558391590100405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2339172075607827350554851067711034664471317986701592214451621947278923523919216455674954606114245432524220794677059412021716268153965603310178005112114951225344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (900581249109013529963617661068748345821457424880113002563874449702385556708898335434857523353984491521825005950667873628360763239276757274418531968164256221757440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-49012047980555869371154517389092338865065859973449757661266985873566357013348628917746325234879033329739533245930397251450962188926361864 : Int) * 2339172075607827350554851067711034664471317986701592214451621947278923523919216455674954606114245432524220794677059412021716268153965603310178005112114951225344 + (65628964987121544407044723470716164594630443857794634313942188082473881755517959537406618258850481177580263941749124141515702875716936532288013746593 : Int) * 166618401689119191834398426203207387739698604961822600576444769875264793700713702630110603490197517452894566027477972377748558391590100405) * (900581249109013529963617661068748345821457424880113002563874449702385556708898335434857523353984491521825005950667873628360763239276757274418531968164256221757440 : Int) = (-264912704359427310656535145462619543701009774270008218396825259768370271034526609123578827471933198734708241887554099006887795145020860258984645978821339380665567 : Int) * 166618401689119191834398426203207387739698604961822600576444769875264793700713702630110603490197517452894566027477972377748558391590100405 * 2339172075607827350554851067711034664471317986701592214451621947278923523919216455674954606114245432524220794677059412021716268153965603310178005112114951225344 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082F04LogY) * q11EdgeS000G021082F04LogP6) / ((1 : Rat) - (q11EdgeS000G021082F04LogY ^ 2))))) = N3.frac (-264912704359427310656535145462619543701009774270008218396825259768370271034526609123578827471933198734708241887554099006887795145020860258984645978821339380665567) (900581249109013529963617661068748345821457424880113002563874449702385556708898335434857523353984491521825005950667873628360763239276757274418531968164256221757440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (900581249109013529963617661068748345821457424880113002563874449702385556708898335434857523353984491521825005950667873628360763239276757274418531968164256221757440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819311138783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (900581249109013529963617661068748345821457424880113002563874449702385556708898335434857523353984491521825005950667873628360763239276757274418531968164256221757440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-264912704359427310656535145462619543701009774270008218396825259768370271034526609123578827471933198734708241887554099006887795145020860258984645978821339380665567 : Int) * 819311138783 + (1 : Int) * 900581249109013529963617661068748345821457424880113002563874449702385556708898335434857523353984491521825005950667873628360763239276757274418531968164256221757440) * (900581249109013529963617661068748345821457424880113002563874449702385556708898335434857523353984491521825005950667873628360763239276757274418531968164256221757440 : Int) = (-264912704358328117436183312239490417574863247272533509605722000020996957445435524392773448147022513202261693211907781364713130652902606563389598284469726419569887 : Int) * 900581249109013529963617661068748345821457424880113002563874449702385556708898335434857523353984491521825005950667873628360763239276757274418531968164256221757440 * 819311138783 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082F04LogY) * q11EdgeS000G021082F04LogP6) / ((1 : Rat) - (q11EdgeS000G021082F04LogY ^ 2))))) + ((q11EdgeS000G021082F04LogUp - q11EdgeS000G021082F04LogDown) / q11EdgeS000G021082F04LogDown)) = N3.frac (-264912704358328117436183312239490417574863247272533509605722000020996957445435524392773448147022513202261693211907781364713130652902606563389598284469726419569887) (900581249109013529963617661068748345821457424880113002563874449702385556708898335434857523353984491521825005950667873628360763239276757274418531968164256221757440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G021082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (900581249109013529963617661068748345821457424880113002563874449702385556708898335434857523353984491521825005950667873628360763239276757274418531968164256221757440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (85886120711232522007333532435297808248658888328563022858035511942137294455423196357236625991247605468924046130244052279316021274497676589433530041519570944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-264912704358328117436183312239490417574863247272533509605722000020996957445435524392773448147022513202261693211907781364713130652902606563389598284469726419569887 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 900581249109013529963617661068748345821457424880113002563874449702385556708898335434857523353984491521825005950667873628360763239276757274418531968164256221757440) * (85886120711232522007333532435297808248658888328563022858035511942137294455423196357236625991247605468924046130244052279316021274497676589433530041519570944000000000000000000000 : Int) = (331926290297705727095694761377130472917434998362309394473497607111279259326231269805146172816698754897442991089572368327182115380699065225156911286518812251621648019156838244177 : Int) * 900581249109013529963617661068748345821457424880113002563874449702385556708898335434857523353984491521825005950667873628360763239276757274418531968164256221757440 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082F04LogY) * q11EdgeS000G021082F04LogP6) / ((1 : Rat) - (q11EdgeS000G021082F04LogY ^ 2))))) + ((q11EdgeS000G021082F04LogUp - q11EdgeS000G021082F04LogDown) / q11EdgeS000G021082F04LogDown)) + ((q11EdgeS000G021082F04LogK : Rat) * L2.hi)) = N3.frac (331926290297705727095694761377130472917434998362309394473497607111279259326231269805146172816698754897442991089572368327182115380699065225156911286518812251621648019156838244177) (85886120711232522007333532435297808248658888328563022858035511942137294455423196357236625991247605468924046130244052279316021274497676589433530041519570944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (85886120711232522007333532435297808248658888328563022858035511942137294455423196357236625991247605468924046130244052279316021274497676589433530041519570944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249310746826 : Int) * 85886120711232522007333532435297808248658888328563022858035511942137294455423196357236625991247605468924046130244052279316021274497676589433530041519570944000000000000000000000 ≤ (331926290292781573170195902933755110103639939186650916629589881517865956291641576699375249058290478186515927689064724834821767621758430292479904240424962679476300310282232537263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29920761258212561991150913381609721351125304995848048935106826996287101236023613857569844059707791177236541491464530234597510087597162143220781751307677628631367017391705817088 rfl
  have hInt115 : (331926290292781573170195902933755110103639939186650916629589881517865956291641576699375249058290478186515927689064724834821767621758430292479904240424962679476300310282232537263 : Int) * 1099511627776 < ((4249310746826 : Int)+1) * 85886120711232522007333532435297808248658888328563022858035511942137294455423196357236625991247605468924046130244052279316021274497676589433530041519570944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55965359453019960016182619053688086897533583332714973922928684945850193219399582499666781931539814291687504638779522044718511186900514446212748290211893315368632982608294182911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082F04LogY) * q11EdgeS000G021082F04LogP6) / ((1 : Rat) - (q11EdgeS000G021082F04LogY ^ 2))))) + ((q11EdgeS000G021082F04LogK : Rat) * L2.lo))) = N3.frac (4249310746826) 1099511627776 := root129_rdn_cert (4249310746826 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (85886120711232522007333532435297808248658888328563022858035511942137294455423196357236625991247605468924046130244052279316021274497676589433530041519570944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249310746890 : Int)-1) * 85886120711232522007333532435297808248658888328563022858035511942137294455423196357236625991247605468924046130244052279316021274497676589433530041519570944000000000000000000000 < (331926290297705727095694761377130472917434998362309394473497607111279259326231269805146172816698754897442991089572368327182115380699065225156911286518812251621648019156838244177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33259654495393755434585061128232903980113031105791820834665938136111449542835564330338499833555532138734556301108621427939341972907727507378394667187116006861248896583023460351 rfl
  have hInt119 : (331926290297705727095694761377130472917434998362309394473497607111279259326231269805146172816698754897442991089572368327182115380699065225156911286518812251621648019156838244177 : Int) * 1099511627776 ≤ (4249310746890 : Int) * 85886120711232522007333532435297808248658888328563022858035511942137294455423196357236625991247605468924046130244052279316021274497676589433530041519570944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52626466215838766572748471307064904268545857222771202023369573806025844912587632026898126157692073330189489829135430851376679301589949082055135374332454937138751103416976539648 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082F04LogY) * q11EdgeS000G021082F04LogP6) / ((1 : Rat) - (q11EdgeS000G021082F04LogY ^ 2))))) + ((q11EdgeS000G021082F04LogUp - q11EdgeS000G021082F04LogDown) / q11EdgeS000G021082F04LogDown)) + ((q11EdgeS000G021082F04LogK : Rat) * L2.hi))) = N3.frac (4249310746890) 1099511627776 := root129_rup_cert (4249310746890 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G021082F04LogPositive.lo = N3.frac (2124655373413) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G021082F04LogPositive.hi = N3.frac (2124655373445) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249310746826 : Int) * 549755813888 = (2124655373413 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082F04LogY) * q11EdgeS000G021082F04LogP6) / ((1 : Rat) - (q11EdgeS000G021082F04LogY ^ 2))))) + ((q11EdgeS000G021082F04LogK : Rat) * L2.lo))) = q11EdgeS000G021082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249310746890 : Int) * 549755813888 = (2124655373445 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G021082F04LogY * q11EdgeS000G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082F04LogY) * q11EdgeS000G021082F04LogP6) / ((1 : Rat) - (q11EdgeS000G021082F04LogY ^ 2))))) + ((q11EdgeS000G021082F04LogUp - q11EdgeS000G021082F04LogDown) / q11EdgeS000G021082F04LogDown)) + ((q11EdgeS000G021082F04LogK : Rat) * L2.hi))) = q11EdgeS000G021082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G021082F04LogValue : QI := ⟨((2124655373413 : Rat) / 549755813888), ((2124655373445 : Rat) / 549755813888)⟩
theorem q11EdgeS000G021082F04LogValue_exact : logI q11EdgeS000G021082F04LogArgument = q11EdgeS000G021082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G021082F04LogArgument q11EdgeS000G021082F04LogK q11EdgeS000G021082F04LogPositive q11EdgeS000G021082F04LogValue q11EdgeS000G021082F04LogK_exact q11EdgeS000G021082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F04LogArgument = N3.frac (4659778314566521471039840846673320130545481) (97709378136278240986551522360162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97709378136278240986551522360162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97709378136278240986551522360162024999999 rfl
  have hInt7 : (0 : Int) * 97709378136278240986551522360162025000000 < (4659778314566521471039840846673320130545481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4659778314566521471039840846673320130545480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G021082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082F04LogPositive.lo = N3.frac (2124655373413) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G021082F04LogPositive.hi = N3.frac (2124655373445) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G021082F04LogValue.lo = N3.frac (2124655373413) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G021082F04LogValue.hi = N3.frac (2124655373445) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2124655373413 : Int) * 549755813888 = (2124655373413 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G021082F04LogPositive.lo = q11EdgeS000G021082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2124655373445 : Int) * 549755813888 = (2124655373445 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G021082F04LogPositive.hi = q11EdgeS000G021082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G021082F04AtanMagnitude : Rat := ((2158619704551542630941 : Rat) / 11801935787500000000)
def q11EdgeS000G021082F04AtanReduced : Rat := ((11801935787500000000 : Rat) / 2158619704551542630941)
def q11EdgeS000G021082F04AtanRatio : Rat := ((11801935787500000000 : Rat) / 2158619704551542630941)
def q11EdgeS000G021082F04AtanDown : Rat := ((3005709065 : Rat) / 549755813888)
def q11EdgeS000G021082F04AtanUp : Rat := ((6011418131 : Rat) / 1099511627776)
def q11EdgeS000G021082F04AtanIndex : Nat := 0
theorem q11EdgeS000G021082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G021082F04AtanArgument = q11EdgeS000G021082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G021082F04AtanArgument = N3.frac (2158619704551542630941) (11801935787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt5 : (0 : Int) * 11801935787500000000 ≤ (2158619704551542630941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2158619704551542630941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G021082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G021082F04AtanMagnitude = N3.frac (2158619704551542630941) (11801935787500000000) := rfl
  have hInt8 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2158619704551542630941 : Int) * 11801935787500000000 = (2158619704551542630941 : Int) * 11801935787500000000 := rfl
  have hBridge11 : q11EdgeS000G021082F04AtanArgument = q11EdgeS000G021082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G021082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G021082F04AtanMagnitude = q11EdgeS000G021082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G021082F04AtanMagnitude = N3.frac (2158619704551542630941) (11801935787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt5 : (1 : Int) * 11801935787500000000 < (2158619704551542630941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2146817768764042630940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G021082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2158619704551542630941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2158619704551542630941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11801935787500000000 * (2158619704551542630941 : Int) = (11801935787500000000 : Int) * 1 * (2158619704551542630941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G021082F04AtanMagnitude) = N3.frac (11801935787500000000) (2158619704551542630941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G021082F04AtanReduced = N3.frac (11801935787500000000) (2158619704551542630941) := rfl
  have hInt14 : (2158619704551542630941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2158619704551542630941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11801935787500000000 : Int) * 2158619704551542630941 = (11801935787500000000 : Int) * 2158619704551542630941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G021082F04AtanMagnitude) = q11EdgeS000G021082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G021082F04AtanIndex_exact : atIdx q11EdgeS000G021082F04AtanReduced = q11EdgeS000G021082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G021082F04AtanReduced = N3.frac (11801935787500000000) (2158619704551542630941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2158619704551542630941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2158619704551542630940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11801935787500000000 : Int) * 8 < (1 : Int) * 2158619704551542630941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2064204218251542630940 rfl
  have hBridge13 : q11EdgeS000G021082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G021082F04AtanIndex]
theorem q11EdgeS000G021082F04AtanRatio_exact : (q11EdgeS000G021082F04AtanReduced - (q11EdgeS000G021082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G021082F04AtanReduced * ((q11EdgeS000G021082F04AtanIndex : Rat) / 4)) = q11EdgeS000G021082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G021082F04AtanReduced = N3.frac (11801935787500000000) (2158619704551542630941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G021082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G021082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G021082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G021082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2158619704551542630941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2158619704551542630941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11801935787500000000 : Int) * 1 - (0 : Int) * 2158619704551542630941) * (2158619704551542630941 : Int) = (11801935787500000000 : Int) * 2158619704551542630941 * 1 := rfl
  have hBridge16 : (q11EdgeS000G021082F04AtanReduced - ((q11EdgeS000G021082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (11801935787500000000) (2158619704551542630941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2158619704551542630941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11801935787500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2158619704551542630941 * 1 := rfl
  have hBridge22 : (q11EdgeS000G021082F04AtanReduced * ((q11EdgeS000G021082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G021082F04AtanReduced * ((q11EdgeS000G021082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2158619704551542630941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2158619704551542630941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11801935787500000000 : Int) * 1 * (2158619704551542630941 : Int) = (11801935787500000000 : Int) * 2158619704551542630941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082F04AtanReduced - ((q11EdgeS000G021082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082F04AtanReduced * ((q11EdgeS000G021082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11801935787500000000) (2158619704551542630941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G021082F04AtanRatio = N3.frac (11801935787500000000) (2158619704551542630941) := rfl
  have hInt35 : (2158619704551542630941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2158619704551542630941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11801935787500000000 : Int) * 2158619704551542630941 = (11801935787500000000 : Int) * 2158619704551542630941 := rfl
  have hBridge38 : ((q11EdgeS000G021082F04AtanReduced - ((q11EdgeS000G021082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082F04AtanReduced * ((q11EdgeS000G021082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G021082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G021082F04AtanDown_exact : rdn q11EdgeS000G021082F04AtanRatio = q11EdgeS000G021082F04AtanDown := by
  have hBridge1 : q11EdgeS000G021082F04AtanRatio = N3.frac (11801935787500000000) (2158619704551542630941) := rfl
  have hInt2 : 0 < (2158619704551542630941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6011418130 : Int) * 2158619704551542630941 ≤ (11801935787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 905566542493373639670 rfl
  have hInt4 : (11801935787500000000 : Int) * 1099511627776 < ((6011418130 : Int)+1) * 2158619704551542630941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253053162058168991270 rfl
  have hBridge5 : (rdn q11EdgeS000G021082F04AtanRatio) = N3.frac (6011418130) 1099511627776 := root129_rdn_cert (6011418130 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082F04AtanDown = N3.frac (3005709065) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6011418130 : Int) * 549755813888 = (3005709065 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G021082F04AtanRatio) = q11EdgeS000G021082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G021082F04AtanUp_exact : rup q11EdgeS000G021082F04AtanRatio = q11EdgeS000G021082F04AtanUp := by
  have hBridge1 : q11EdgeS000G021082F04AtanRatio = N3.frac (11801935787500000000) (2158619704551542630941) := rfl
  have hInt2 : 0 < (2158619704551542630941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6011418131 : Int)-1) * 2158619704551542630941 < (11801935787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 905566542493373639669 rfl
  have hInt4 : (11801935787500000000 : Int) * 1099511627776 ≤ (6011418131 : Int) * 2158619704551542630941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1253053162058168991271 rfl
  have hBridge5 : (rup q11EdgeS000G021082F04AtanRatio) = N3.frac (6011418131) 1099511627776 := root129_rup_cert (6011418131 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082F04AtanUp = N3.frac (6011418131) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6011418131 : Int) * 1099511627776 = (6011418131 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G021082F04AtanRatio) = q11EdgeS000G021082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G021082F04AtanH0 : Rat := ((1747540366499267282292596950575801727704343066772090442036285871496645218947828697599668207784253281381247044392577234257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS000G021082F04AtanH1 : Rat := ((1927359984535496943188496546336479988552322379182156058156405306357055081308999791822741616582911 : Rat) / (693 * 2 ^ 312))
def q11EdgeS000G021082F04AtanH2 : Rat := ((19131232395645054165896061460910944179115740951350190533925047529918699637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G021082F04AtanH3 : Rat := ((9042831141808092986956794722578234377017550062239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G021082F04AtanH4 : Rat := ((3324464695357379421873959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G021082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082F04AtanP1 : Rat := ((9034286983423174225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G021082F04AtanP2 : Rat := ((81618341298849397074096302774704350625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G021082F04AtanP3 : Rat := ((737363518404785199188832601644486267026956277554862640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G021082F04AtanP4 : Rat := ((6661553636375465085386950744961011540779532409996305899414608377302937890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G021082F04AtanP5 : Rat := ((60182387306482177318851431879786601111989352038441679988630072784958389286674593566463369140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G021082F04AtanP6 : Rat := ((543704958274284001180267764405684843819727716446448417383051982700378674391719294057952385133150456211347900390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G021082F04AtanH6_exact : hsum (-q11EdgeS000G021082F04AtanDown ^ 2) 6 0 = q11EdgeS000G021082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G021082F04AtanDown = N3.frac (3005709065) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3005709065 : Int) * (3005709065 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9034286983423174225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F04AtanDown ^ 2) = (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) := pow_two q11EdgeS000G021082F04AtanDown
  have hBridge8 : (q11EdgeS000G021082F04AtanDown ^ 2) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F04AtanDown ^ 2)) = N3.frac (-9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G021082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G021082F04AtanH5_exact : hsum (-q11EdgeS000G021082F04AtanDown ^ 2) 5 1 = q11EdgeS000G021082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G021082F04AtanDown = N3.frac (3005709065) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3005709065 : Int) * (3005709065 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9034286983423174225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F04AtanDown ^ 2) = (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) := pow_two q11EdgeS000G021082F04AtanDown
  have hBridge8 : (q11EdgeS000G021082F04AtanDown ^ 2) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F04AtanDown ^ 2)) = N3.frac (-9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9034286983423174225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F04AtanDown ^ 2)) * q11EdgeS000G021082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082F04AtanDown ^ 2)) * q11EdgeS000G021082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082F04AtanDown ^ 2)) * q11EdgeS000G021082F04AtanH6)) = q11EdgeS000G021082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F04AtanDown ^ 2) 5 0 q11EdgeS000G021082F04AtanH6 q11EdgeS000G021082F04AtanH5 q11EdgeS000G021082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_29402cd98743d53f : q11EdgeS000G021082F04AtanH4 = N3.frac (3324464695357379421873959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G021082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F04AtanH4_exact : hsum (-q11EdgeS000G021082F04AtanDown ^ 2) 4 2 = q11EdgeS000G021082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G021082F04AtanDown = N3.frac (3005709065) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3005709065 : Int) * (3005709065 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9034286983423174225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F04AtanDown ^ 2) = (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) := pow_two q11EdgeS000G021082F04AtanDown
  have hBridge8 : (q11EdgeS000G021082F04AtanDown ^ 2) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F04AtanDown ^ 2)) = N3.frac (-9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F04AtanH4 = N3.frac (3324464695357379421873959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_29402cd98743d53f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9034286983423174225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-9034286983423174225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F04AtanDown ^ 2)) * q11EdgeS000G021082F04AtanH5) = N3.frac (-9034286983423174225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-9034286983423174225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324464695357379421873959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082F04AtanDown ^ 2)) * q11EdgeS000G021082F04AtanH5)) = N3.frac (3324464695357379421873959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324464695357379421873959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324464695357379421873959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082F04AtanDown ^ 2)) * q11EdgeS000G021082F04AtanH5)) = q11EdgeS000G021082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F04AtanDown ^ 2) 4 1 q11EdgeS000G021082F04AtanH5 q11EdgeS000G021082F04AtanH4 q11EdgeS000G021082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bd669273880a5bc6 : q11EdgeS000G021082F04AtanH3 = N3.frac (9042831141808092986956794722578234377017550062239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G021082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F04AtanH3_exact : hsum (-q11EdgeS000G021082F04AtanDown ^ 2) 3 3 = q11EdgeS000G021082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G021082F04AtanDown = N3.frac (3005709065) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3005709065 : Int) * (3005709065 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9034286983423174225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F04AtanDown ^ 2) = (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) := pow_two q11EdgeS000G021082F04AtanDown
  have hBridge8 : (q11EdgeS000G021082F04AtanDown ^ 2) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F04AtanDown ^ 2)) = N3.frac (-9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F04AtanH3 = N3.frac (9042831141808092986956794722578234377017550062239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bd669273880a5bc6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F04AtanH4 = N3.frac (3324464695357379421873959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_29402cd98743d53f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9034286983423174225 : Int) * (3324464695357379421873959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-30034168124117061215025693395258157647506775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F04AtanDown ^ 2)) * q11EdgeS000G021082F04AtanH4) = N3.frac (-30034168124117061215025693395258157647506775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-30034168124117061215025693395258157647506775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042831141808092986956794722578234377017550062239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082F04AtanDown ^ 2)) * q11EdgeS000G021082F04AtanH4)) = N3.frac (9042831141808092986956794722578234377017550062239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042831141808092986956794722578234377017550062239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042831141808092986956794722578234377017550062239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082F04AtanDown ^ 2)) * q11EdgeS000G021082F04AtanH4)) = q11EdgeS000G021082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F04AtanDown ^ 2) 3 2 q11EdgeS000G021082F04AtanH4 q11EdgeS000G021082F04AtanH3 q11EdgeS000G021082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3c57b941b1e0f720 : q11EdgeS000G021082F04AtanH2 = N3.frac (19131232395645054165896061460910944179115740951350190533925047529918699637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G021082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F04AtanH2_exact : hsum (-q11EdgeS000G021082F04AtanDown ^ 2) 2 4 = q11EdgeS000G021082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G021082F04AtanDown = N3.frac (3005709065) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3005709065 : Int) * (3005709065 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9034286983423174225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F04AtanDown ^ 2) = (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) := pow_two q11EdgeS000G021082F04AtanDown
  have hBridge8 : (q11EdgeS000G021082F04AtanDown ^ 2) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F04AtanDown ^ 2)) = N3.frac (-9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F04AtanH2 = N3.frac (19131232395645054165896061460910944179115740951350190533925047529918699637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3c57b941b1e0f720
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F04AtanH3 = N3.frac (9042831141808092986956794722578234377017550062239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bd669273880a5bc6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9034286983423174225 : Int) * (9042831141808092986956794722578234377017550062239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-81695531677730574616357864194075015746623901224199397093923690589775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F04AtanDown ^ 2)) * q11EdgeS000G021082F04AtanH3) = N3.frac (-81695531677730574616357864194075015746623901224199397093923690589775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-81695531677730574616357864194075015746623901224199397093923690589775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131232395645054165896061460910944179115740951350190533925047529918699637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082F04AtanDown ^ 2)) * q11EdgeS000G021082F04AtanH3)) = N3.frac (19131232395645054165896061460910944179115740951350190533925047529918699637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131232395645054165896061460910944179115740951350190533925047529918699637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131232395645054165896061460910944179115740951350190533925047529918699637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082F04AtanDown ^ 2)) * q11EdgeS000G021082F04AtanH3)) = q11EdgeS000G021082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F04AtanDown ^ 2) 2 3 q11EdgeS000G021082F04AtanH3 q11EdgeS000G021082F04AtanH2 q11EdgeS000G021082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0cbf5bba22929b95 : q11EdgeS000G021082F04AtanH1 = N3.frac (1927359984535496943188496546336479988552322379182156058156405306357055081308999791822741616582911) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G021082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F04AtanH1_exact : hsum (-q11EdgeS000G021082F04AtanDown ^ 2) 1 5 = q11EdgeS000G021082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G021082F04AtanDown = N3.frac (3005709065) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3005709065 : Int) * (3005709065 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9034286983423174225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F04AtanDown ^ 2) = (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) := pow_two q11EdgeS000G021082F04AtanDown
  have hBridge8 : (q11EdgeS000G021082F04AtanDown ^ 2) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F04AtanDown ^ 2)) = N3.frac (-9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F04AtanH1 = N3.frac (1927359984535496943188496546336479988552322379182156058156405306357055081308999791822741616582911) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0cbf5bba22929b95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F04AtanH2 = N3.frac (19131232395645054165896061460910944179115740951350190533925047529918699637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3c57b941b1e0f720
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9034286983423174225 : Int) * (19131232395645054165896061460910944179115740951350190533925047529918699637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-34567408761763972636321339951802358711779663104839725495519451275999375875079487040579051265 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F04AtanDown ^ 2)) * q11EdgeS000G021082F04AtanH2) = N3.frac (-34567408761763972636321339951802358711779663104839725495519451275999375875079487040579051265) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-34567408761763972636321339951802358711779663104839725495519451275999375875079487040579051265 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1927359984535496943188496546336479988552322379182156058156405306357055081308999791822741616582911 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082F04AtanDown ^ 2)) * q11EdgeS000G021082F04AtanH2)) = N3.frac (1927359984535496943188496546336479988552322379182156058156405306357055081308999791822741616582911) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1927359984535496943188496546336479988552322379182156058156405306357055081308999791822741616582911 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1927359984535496943188496546336479988552322379182156058156405306357055081308999791822741616582911 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082F04AtanDown ^ 2)) * q11EdgeS000G021082F04AtanH2)) = q11EdgeS000G021082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F04AtanDown ^ 2) 1 4 q11EdgeS000G021082F04AtanH2 q11EdgeS000G021082F04AtanH1 q11EdgeS000G021082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_677dee473434c37f : q11EdgeS000G021082F04AtanH0 = N3.frac (1747540366499267282292596950575801727704343066772090442036285871496645218947828697599668207784253281381247044392577234257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G021082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F04AtanH0_exact : hsum (-q11EdgeS000G021082F04AtanDown ^ 2) 0 6 = q11EdgeS000G021082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G021082F04AtanDown = N3.frac (3005709065) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3005709065 : Int) * (3005709065 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9034286983423174225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F04AtanDown ^ 2) = (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) := pow_two q11EdgeS000G021082F04AtanDown
  have hBridge8 : (q11EdgeS000G021082F04AtanDown ^ 2) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F04AtanDown ^ 2)) = N3.frac (-9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F04AtanH0 = N3.frac (1747540366499267282292596950575801727704343066772090442036285871496645218947828697599668207784253281381247044392577234257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_677dee473434c37f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F04AtanH1 = N3.frac (1927359984535496943188496546336479988552322379182156058156405306357055081308999791822741616582911) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0cbf5bba22929b95
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9034286983423174225 : Int) * (1927359984535496943188496546336479988552322379182156058156405306357055081308999791822741616582911 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-17412323220659730403035945767831778553529351593048580556837568461033061615587437777329152402497119808520233510668975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F04AtanDown ^ 2)) * q11EdgeS000G021082F04AtanH1) = N3.frac (-17412323220659730403035945767831778553529351593048580556837568461033061615587437777329152402497119808520233510668975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-17412323220659730403035945767831778553529351593048580556837568461033061615587437777329152402497119808520233510668975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1747540366499267282292596950575801727704343066772090442036285871496645218947828697599668207784253281381247044392577234257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082F04AtanDown ^ 2)) * q11EdgeS000G021082F04AtanH1)) = N3.frac (1747540366499267282292596950575801727704343066772090442036285871496645218947828697599668207784253281381247044392577234257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1747540366499267282292596950575801727704343066772090442036285871496645218947828697599668207784253281381247044392577234257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1747540366499267282292596950575801727704343066772090442036285871496645218947828697599668207784253281381247044392577234257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082F04AtanDown ^ 2)) * q11EdgeS000G021082F04AtanH1)) = q11EdgeS000G021082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F04AtanDown ^ 2) 0 5 q11EdgeS000G021082F04AtanH1 q11EdgeS000G021082F04AtanH0 q11EdgeS000G021082F04AtanH1_exact hBridge33
theorem q11EdgeS000G021082F04AtanP0_exact : (q11EdgeS000G021082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G021082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G021082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_078598c228ff96af : q11EdgeS000G021082F04AtanP1 = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G021082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F04AtanP1_exact : (q11EdgeS000G021082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G021082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G021082F04AtanP1 = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_078598c228ff96af
  have hBridge2 : q11EdgeS000G021082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082F04AtanDown = N3.frac (3005709065) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3005709065 : Int) * (3005709065 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9034286983423174225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F04AtanDown ^ 2) = (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) := pow_two q11EdgeS000G021082F04AtanDown
  have hBridge10 : (q11EdgeS000G021082F04AtanDown ^ 2) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9034286983423174225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9034286983423174225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F04AtanP0 * (q11EdgeS000G021082F04AtanDown ^ 2)) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9034286983423174225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (9034286983423174225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F04AtanP0 * (q11EdgeS000G021082F04AtanDown ^ 2)) = q11EdgeS000G021082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F04AtanDown ^ 2) 0 q11EdgeS000G021082F04AtanP0 q11EdgeS000G021082F04AtanP1 q11EdgeS000G021082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_68128c59f24a7cf0 : q11EdgeS000G021082F04AtanP2 = N3.frac (81618341298849397074096302774704350625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G021082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F04AtanP2_exact : (q11EdgeS000G021082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G021082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G021082F04AtanP2 = N3.frac (81618341298849397074096302774704350625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_68128c59f24a7cf0
  have hBridge2 : q11EdgeS000G021082F04AtanP1 = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_078598c228ff96af
  have hBridge3 : q11EdgeS000G021082F04AtanDown = N3.frac (3005709065) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3005709065 : Int) * (3005709065 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9034286983423174225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F04AtanDown ^ 2) = (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) := pow_two q11EdgeS000G021082F04AtanDown
  have hBridge10 : (q11EdgeS000G021082F04AtanDown ^ 2) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9034286983423174225 : Int) * (9034286983423174225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (81618341298849397074096302774704350625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F04AtanP1 * (q11EdgeS000G021082F04AtanDown ^ 2)) = N3.frac (81618341298849397074096302774704350625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81618341298849397074096302774704350625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (81618341298849397074096302774704350625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F04AtanP1 * (q11EdgeS000G021082F04AtanDown ^ 2)) = q11EdgeS000G021082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F04AtanDown ^ 2) 1 q11EdgeS000G021082F04AtanP1 q11EdgeS000G021082F04AtanP2 q11EdgeS000G021082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_688f075878c67bb1 : q11EdgeS000G021082F04AtanP3 = N3.frac (737363518404785199188832601644486267026956277554862640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G021082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F04AtanP3_exact : (q11EdgeS000G021082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G021082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G021082F04AtanP3 = N3.frac (737363518404785199188832601644486267026956277554862640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_688f075878c67bb1
  have hBridge2 : q11EdgeS000G021082F04AtanP2 = N3.frac (81618341298849397074096302774704350625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_68128c59f24a7cf0
  have hBridge3 : q11EdgeS000G021082F04AtanDown = N3.frac (3005709065) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3005709065 : Int) * (3005709065 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9034286983423174225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F04AtanDown ^ 2) = (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) := pow_two q11EdgeS000G021082F04AtanDown
  have hBridge10 : (q11EdgeS000G021082F04AtanDown ^ 2) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81618341298849397074096302774704350625 : Int) * (9034286983423174225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (737363518404785199188832601644486267026956277554862640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F04AtanP2 * (q11EdgeS000G021082F04AtanDown ^ 2)) = N3.frac (737363518404785199188832601644486267026956277554862640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (737363518404785199188832601644486267026956277554862640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (737363518404785199188832601644486267026956277554862640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F04AtanP2 * (q11EdgeS000G021082F04AtanDown ^ 2)) = q11EdgeS000G021082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F04AtanDown ^ 2) 2 q11EdgeS000G021082F04AtanP2 q11EdgeS000G021082F04AtanP3 q11EdgeS000G021082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_91e8e95e3feb13e2 : q11EdgeS000G021082F04AtanP4 = N3.frac (6661553636375465085386950744961011540779532409996305899414608377302937890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G021082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F04AtanP4_exact : (q11EdgeS000G021082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G021082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G021082F04AtanP4 = N3.frac (6661553636375465085386950744961011540779532409996305899414608377302937890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_91e8e95e3feb13e2
  have hBridge2 : q11EdgeS000G021082F04AtanP3 = N3.frac (737363518404785199188832601644486267026956277554862640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_688f075878c67bb1
  have hBridge3 : q11EdgeS000G021082F04AtanDown = N3.frac (3005709065) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3005709065 : Int) * (3005709065 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9034286983423174225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F04AtanDown ^ 2) = (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) := pow_two q11EdgeS000G021082F04AtanDown
  have hBridge10 : (q11EdgeS000G021082F04AtanDown ^ 2) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (737363518404785199188832601644486267026956277554862640625 : Int) * (9034286983423174225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6661553636375465085386950744961011540779532409996305899414608377302937890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F04AtanP3 * (q11EdgeS000G021082F04AtanDown ^ 2)) = N3.frac (6661553636375465085386950744961011540779532409996305899414608377302937890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6661553636375465085386950744961011540779532409996305899414608377302937890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6661553636375465085386950744961011540779532409996305899414608377302937890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F04AtanP3 * (q11EdgeS000G021082F04AtanDown ^ 2)) = q11EdgeS000G021082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F04AtanDown ^ 2) 3 q11EdgeS000G021082F04AtanP3 q11EdgeS000G021082F04AtanP4 q11EdgeS000G021082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_08a4d047299412f3 : q11EdgeS000G021082F04AtanP5 = N3.frac (60182387306482177318851431879786601111989352038441679988630072784958389286674593566463369140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G021082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F04AtanP5_exact : (q11EdgeS000G021082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G021082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G021082F04AtanP5 = N3.frac (60182387306482177318851431879786601111989352038441679988630072784958389286674593566463369140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_08a4d047299412f3
  have hBridge2 : q11EdgeS000G021082F04AtanP4 = N3.frac (6661553636375465085386950744961011540779532409996305899414608377302937890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_91e8e95e3feb13e2
  have hBridge3 : q11EdgeS000G021082F04AtanDown = N3.frac (3005709065) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3005709065 : Int) * (3005709065 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9034286983423174225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F04AtanDown ^ 2) = (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) := pow_two q11EdgeS000G021082F04AtanDown
  have hBridge10 : (q11EdgeS000G021082F04AtanDown ^ 2) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6661553636375465085386950744961011540779532409996305899414608377302937890625 : Int) * (9034286983423174225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (60182387306482177318851431879786601111989352038441679988630072784958389286674593566463369140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F04AtanP4 * (q11EdgeS000G021082F04AtanDown ^ 2)) = N3.frac (60182387306482177318851431879786601111989352038441679988630072784958389286674593566463369140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60182387306482177318851431879786601111989352038441679988630072784958389286674593566463369140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (60182387306482177318851431879786601111989352038441679988630072784958389286674593566463369140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F04AtanP4 * (q11EdgeS000G021082F04AtanDown ^ 2)) = q11EdgeS000G021082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F04AtanDown ^ 2) 4 q11EdgeS000G021082F04AtanP4 q11EdgeS000G021082F04AtanP5 q11EdgeS000G021082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_79eaf3a0e4e30088 : q11EdgeS000G021082F04AtanP6 = N3.frac (543704958274284001180267764405684843819727716446448417383051982700378674391719294057952385133150456211347900390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G021082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F04AtanP6_exact : (q11EdgeS000G021082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G021082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G021082F04AtanP6 = N3.frac (543704958274284001180267764405684843819727716446448417383051982700378674391719294057952385133150456211347900390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_79eaf3a0e4e30088
  have hBridge2 : q11EdgeS000G021082F04AtanP5 = N3.frac (60182387306482177318851431879786601111989352038441679988630072784958389286674593566463369140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_08a4d047299412f3
  have hBridge3 : q11EdgeS000G021082F04AtanDown = N3.frac (3005709065) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3005709065 : Int) * (3005709065 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9034286983423174225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F04AtanDown ^ 2) = (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanDown) := pow_two q11EdgeS000G021082F04AtanDown
  have hBridge10 : (q11EdgeS000G021082F04AtanDown ^ 2) = N3.frac (9034286983423174225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60182387306482177318851431879786601111989352038441679988630072784958389286674593566463369140625 : Int) * (9034286983423174225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (543704958274284001180267764405684843819727716446448417383051982700378674391719294057952385133150456211347900390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F04AtanP5 * (q11EdgeS000G021082F04AtanDown ^ 2)) = N3.frac (543704958274284001180267764405684843819727716446448417383051982700378674391719294057952385133150456211347900390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (543704958274284001180267764405684843819727716446448417383051982700378674391719294057952385133150456211347900390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (543704958274284001180267764405684843819727716446448417383051982700378674391719294057952385133150456211347900390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F04AtanP5 * (q11EdgeS000G021082F04AtanDown ^ 2)) = q11EdgeS000G021082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F04AtanDown ^ 2) 5 q11EdgeS000G021082F04AtanP5 q11EdgeS000G021082F04AtanP6 q11EdgeS000G021082F04AtanP5_exact hBridge19
def q11EdgeS000G021082F04AtanSeries : QI := ⟨((20637504052099043363716921699041114891537597231793061231098222315713927288063235524763299172182664952631162630131926317400865054829229773668275511641805635 : Rat) / (9009 * 2 ^ 507)), ((20637504055532128408858129466505948157346642778372197448583535573740846292289946474564487370111556399207988663245110288696021986359311270480138151085698237 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G021082F04AtanShifted : QI := ⟨((20637504052099043363716921699041114891537597231793061231098222315713927288063235524763299172182664952631162630131926317400865054829229773668275511641805635 : Rat) / (9009 * 2 ^ 507)), ((20637504055532128408858129466505948157346642778372197448583535573740846292289946474564487370111556399207988663245110288696021986359311270480138151085698237 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G021082F04AtanPositive : QI := ⟨((563495061724696644369527992178634267503413024672336673867291330342717089193248145732234824680429421003473403815479782283813729970105371966718523738426182505009855218069971 : Rat) / (859165191650390625 * 2 ^ 507)), ((563495061725024048874686873594845213797649808097950061385732524810397083799727589567332628997511550272895991153034922695613108683656454792554130039595186636885003942743597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G021082F04AtanValue : QI := ⟨((215137183493 : Rat) / 137438953472), ((860548733973 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0fc1b91c50bf104a : q11EdgeS000G021082F04AtanSeries.lo = N3.frac (20637504052099043363716921699041114891537597231793061231098222315713927288063235524763299172182664952631162630131926317400865054829229773668275511641805635) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f3b26e0ccbf791e : q11EdgeS000G021082F04AtanSeries.hi = N3.frac (20637504055532128408858129466505948157346642778372197448583535573740846292289946474564487370111556399207988663245110288696021986359311270480138151085698237) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F04AtanSeries_exact : atser q11EdgeS000G021082F04AtanRatio = q11EdgeS000G021082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G021082F04AtanRatio q11EdgeS000G021082F04AtanDown q11EdgeS000G021082F04AtanUp q11EdgeS000G021082F04AtanH0 q11EdgeS000G021082F04AtanP6 q11EdgeS000G021082F04AtanSeries
    q11EdgeS000G021082F04AtanDown_exact q11EdgeS000G021082F04AtanUp_exact q11EdgeS000G021082F04AtanH0_exact q11EdgeS000G021082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F04AtanDown = N3.frac (3005709065) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G021082F04AtanUp = N3.frac (6011418131) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G021082F04AtanH0 = N3.frac (1747540366499267282292596950575801727704343066772090442036285871496645218947828697599668207784253281381247044392577234257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_677dee473434c37f
  have hBridge7 : q11EdgeS000G021082F04AtanP6 = N3.frac (543704958274284001180267764405684843819727716446448417383051982700378674391719294057952385133150456211347900390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_79eaf3a0e4e30088
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (3005709065 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3005709065 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G021082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (3005709065 : Int) * (1747540366499267282292596950575801727704343066772090442036285871496645218947828697599668207784253281381247044392577234257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (5252597921040269986244772636737044222603605595666772530628321502888891651680398478442466473129433652103609962335226811718893439705 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanH0) = N3.frac (5252597921040269986244772636737044222603605595666772530628321502888891651680398478442466473129433652103609962335226811718893439705) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3005709065 : Int) * (543704958274284001180267764405684843819727716446448417383051982700378674391719294057952385133150456211347900390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1634218921770462178732001518601451272602064823154839595183142921768751360551874043085388119333081558243333940072818603515625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanP6) = N3.frac (1634218921770462178732001518601451272602064823154839595183142921768751360551874043085388119333081558243333940072818603515625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1634218921770462178732001518601451272602064823154839595183142921768751360551874043085388119333081558243333940072818603515625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1634218921770462178732001518601451272602064823154839595183142921768751360551874043085388119333081558243333940072818603515625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanP6) / (13 : Rat)) = N3.frac (1634218921770462178732001518601451272602064823154839595183142921768751360551874043085388119333081558243333940072818603515625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((5252597921040269986244772636737044222603605595666772530628321502888891651680398478442466473129433652103609962335226811718893439705 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1634218921770462178732001518601451272602064823154839595183142921768751360551874043085388119333081558243333940072818603515625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (20637504052099043363716921699041114891537597231793061231098222315713927288063235524763299172182664952631162630131926317400865054829229773668275511641805635 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanH0) - ((q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanP6) / (13 : Rat))) = N3.frac (20637504052099043363716921699041114891537597231793061231098222315713927288063235524763299172182664952631162630131926317400865054829229773668275511641805635) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((5252597921040269986244772636737044222603605595666772530628321502888891651680398478442466473129433652103609962335226811718893439705 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1634218921770462178732001518601451272602064823154839595183142921768751360551874043085388119333081558243333940072818603515625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (20637504052099043363716921701306142317111457811515615335879833779540389132955843203687135261754154338356060053848274250796516094554490614609202096114461885 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanH0) + ((q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanP6) / (13 : Rat))) = N3.frac (20637504052099043363716921701306142317111457811515615335879833779540389132955843203687135261754154338356060053848274250796516094554490614609202096114461885) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6011418131 : Int) * 549755813888 - (3005709065 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G021082F04AtanUp - q11EdgeS000G021082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((20637504052099043363716921701306142317111457811515615335879833779540389132955843203687135261754154338356060053848274250796516094554490614609202096114461885 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (20637504055532128408858129466505948157346642778372197448583535573740846292289946474564487370111556399207988663245110288696021986359311270480138151085698237 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanH0) + ((q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G021082F04AtanUp - q11EdgeS000G021082F04AtanDown)) = N3.frac (20637504055532128408858129466505948157346642778372197448583535573740846292289946474564487370111556399207988663245110288696021986359311270480138151085698237) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G021082F04AtanSeries.lo = N3.frac (20637504052099043363716921699041114891537597231793061231098222315713927288063235524763299172182664952631162630131926317400865054829229773668275511641805635) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0fc1b91c50bf104a
  have hBridge52 : q11EdgeS000G021082F04AtanSeries.hi = N3.frac (20637504055532128408858129466505948157346642778372197448583535573740846292289946474564487370111556399207988663245110288696021986359311270480138151085698237) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f3b26e0ccbf791e
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (20637504052099043363716921699041114891537597231793061231098222315713927288063235524763299172182664952631162630131926317400865054829229773668275511641805635 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (20637504052099043363716921699041114891537597231793061231098222315713927288063235524763299172182664952631162630131926317400865054829229773668275511641805635 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanH0) - ((q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanP6) / (13 : Rat))) = q11EdgeS000G021082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (20637504055532128408858129466505948157346642778372197448583535573740846292289946474564487370111556399207988663245110288696021986359311270480138151085698237 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (20637504055532128408858129466505948157346642778372197448583535573740846292289946474564487370111556399207988663245110288696021986359311270480138151085698237 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanH0) + ((q11EdgeS000G021082F04AtanDown * q11EdgeS000G021082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G021082F04AtanUp - q11EdgeS000G021082F04AtanDown)) = q11EdgeS000G021082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_00f48c386420190f : q11EdgeS000G021082F04AtanShifted.lo = N3.frac (20637504052099043363716921699041114891537597231793061231098222315713927288063235524763299172182664952631162630131926317400865054829229773668275511641805635) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f8b5640b32a50d0 : q11EdgeS000G021082F04AtanShifted.hi = N3.frac (20637504055532128408858129466505948157346642778372197448583535573740846292289946474564487370111556399207988663245110288696021986359311270480138151085698237) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F04AtanShifted_exact : atanS q11EdgeS000G021082F04AtanReduced = q11EdgeS000G021082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G021082F04AtanReduced q11EdgeS000G021082F04AtanRatio q11EdgeS000G021082F04AtanIndex q11EdgeS000G021082F04AtanSeries q11EdgeS000G021082F04AtanShifted
    q11EdgeS000G021082F04AtanIndex_exact q11EdgeS000G021082F04AtanRatio_exact q11EdgeS000G021082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F04AtanSeries.lo = N3.frac (20637504052099043363716921699041114891537597231793061231098222315713927288063235524763299172182664952631162630131926317400865054829229773668275511641805635) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0fc1b91c50bf104a
  have hBridge5 : q11EdgeS000G021082F04AtanSeries.hi = N3.frac (20637504055532128408858129466505948157346642778372197448583535573740846292289946474564487370111556399207988663245110288696021986359311270480138151085698237) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f3b26e0ccbf791e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (20637504052099043363716921699041114891537597231793061231098222315713927288063235524763299172182664952631162630131926317400865054829229773668275511641805635 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (20637504052099043363716921699041114891537597231793061231098222315713927288063235524763299172182664952631162630131926317400865054829229773668275511641805635 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G021082F04AtanSeries.lo) = N3.frac (20637504052099043363716921699041114891537597231793061231098222315713927288063235524763299172182664952631162630131926317400865054829229773668275511641805635) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (20637504055532128408858129466505948157346642778372197448583535573740846292289946474564487370111556399207988663245110288696021986359311270480138151085698237 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (20637504055532128408858129466505948157346642778372197448583535573740846292289946474564487370111556399207988663245110288696021986359311270480138151085698237 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G021082F04AtanSeries.hi) = N3.frac (20637504055532128408858129466505948157346642778372197448583535573740846292289946474564487370111556399207988663245110288696021986359311270480138151085698237) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G021082F04AtanShifted.lo = N3.frac (20637504052099043363716921699041114891537597231793061231098222315713927288063235524763299172182664952631162630131926317400865054829229773668275511641805635) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00f48c386420190f
  have hBridge17 : q11EdgeS000G021082F04AtanShifted.hi = N3.frac (20637504055532128408858129466505948157346642778372197448583535573740846292289946474564487370111556399207988663245110288696021986359311270480138151085698237) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f8b5640b32a50d0
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (20637504052099043363716921699041114891537597231793061231098222315713927288063235524763299172182664952631162630131926317400865054829229773668275511641805635 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (20637504052099043363716921699041114891537597231793061231098222315713927288063235524763299172182664952631162630131926317400865054829229773668275511641805635 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G021082F04AtanSeries.lo) = q11EdgeS000G021082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (20637504055532128408858129466505948157346642778372197448583535573740846292289946474564487370111556399207988663245110288696021986359311270480138151085698237 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (20637504055532128408858129466505948157346642778372197448583535573740846292289946474564487370111556399207988663245110288696021986359311270480138151085698237 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G021082F04AtanSeries.hi) = q11EdgeS000G021082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G021082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_028df3a579a78c5b : q11EdgeS000G021082F04AtanPositive.lo = N3.frac (563495061724696644369527992178634267503413024672336673867291330342717089193248145732234824680429421003473403815479782283813729970105371966718523738426182505009855218069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7319600dd8db26ce : q11EdgeS000G021082F04AtanPositive.hi = N3.frac (563495061725024048874686873594845213797649808097950061385732524810397083799727589567332628997511550272895991153034922695613108683656454792554130039595186636885003942743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F04AtanPositive_exact : atanP q11EdgeS000G021082F04AtanMagnitude = q11EdgeS000G021082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G021082F04AtanMagnitude q11EdgeS000G021082F04AtanReduced q11EdgeS000G021082F04AtanShifted q11EdgeS000G021082F04AtanPositive
    q11EdgeS000G021082F04AtanReduced_exact q11EdgeS000G021082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F04AtanMagnitude = N3.frac (2158619704551542630941) (11801935787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt7 : (1 : Int) * 11801935787500000000 < (2158619704551542630941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2146817768764042630940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G021082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G021082F04AtanShifted.lo = N3.frac (20637504052099043363716921699041114891537597231793061231098222315713927288063235524763299172182664952631162630131926317400865054829229773668275511641805635) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00f48c386420190f
  have hBridge24 : q11EdgeS000G021082F04AtanShifted.hi = N3.frac (20637504055532128408858129466505948157346642778372197448583535573740846292289946474564487370111556399207988663245110288696021986359311270480138151085698237) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f8b5640b32a50d0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (20637504055532128408858129466505948157346642778372197448583535573740846292289946474564487370111556399207988663245110288696021986359311270480138151085698237 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (563495061724696644369527992178634267503413024672336673867291330342717089193248145732234824680429421003473403815479782283813729970105371966718523738426182505009855218069971 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082F04AtanShifted.hi) = N3.frac (563495061724696644369527992178634267503413024672336673867291330342717089193248145732234824680429421003473403815479782283813729970105371966718523738426182505009855218069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (20637504052099043363716921699041114891537597231793061231098222315713927288063235524763299172182664952631162630131926317400865054829229773668275511641805635 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (563495061725024048874686873594845213797649808097950061385732524810397083799727589567332628997511550272895991153034922695613108683656454792554130039595186636885003942743597 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082F04AtanShifted.lo) = N3.frac (563495061725024048874686873594845213797649808097950061385732524810397083799727589567332628997511550272895991153034922695613108683656454792554130039595186636885003942743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G021082F04AtanPositive.lo = N3.frac (563495061724696644369527992178634267503413024672336673867291330342717089193248145732234824680429421003473403815479782283813729970105371966718523738426182505009855218069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_028df3a579a78c5b
  have hBridge46 : q11EdgeS000G021082F04AtanPositive.hi = N3.frac (563495061725024048874686873594845213797649808097950061385732524810397083799727589567332628997511550272895991153034922695613108683656454792554130039595186636885003942743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7319600dd8db26ce
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (563495061724696644369527992178634267503413024672336673867291330342717089193248145732234824680429421003473403815479782283813729970105371966718523738426182505009855218069971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (563495061724696644369527992178634267503413024672336673867291330342717089193248145732234824680429421003473403815479782283813729970105371966718523738426182505009855218069971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082F04AtanShifted.hi) = q11EdgeS000G021082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (563495061725024048874686873594845213797649808097950061385732524810397083799727589567332628997511550272895991153034922695613108683656454792554130039595186636885003942743597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (563495061725024048874686873594845213797649808097950061385732524810397083799727589567332628997511550272895991153034922695613108683656454792554130039595186636885003942743597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082F04AtanShifted.lo) = q11EdgeS000G021082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G021082F04AtanValue_exact : atanI q11EdgeS000G021082F04AtanArgument = q11EdgeS000G021082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G021082F04AtanArgument q11EdgeS000G021082F04AtanMagnitude q11EdgeS000G021082F04AtanPositive q11EdgeS000G021082F04AtanValue
    q11EdgeS000G021082F04AtanMagnitude_exact q11EdgeS000G021082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F04AtanArgument = N3.frac (2158619704551542630941) (11801935787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt7 : (0 : Int) * 11801935787500000000 ≤ (2158619704551542630941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2158619704551542630941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G021082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082F04AtanPositive.lo = N3.frac (563495061724696644369527992178634267503413024672336673867291330342717089193248145732234824680429421003473403815479782283813729970105371966718523738426182505009855218069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_028df3a579a78c5b
  have hBridge10 : q11EdgeS000G021082F04AtanPositive.hi = N3.frac (563495061725024048874686873594845213797649808097950061385732524810397083799727589567332628997511550272895991153034922695613108683656454792554130039595186636885003942743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7319600dd8db26ce
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1721097467944 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (563495061724696644369527992178634267503413024672336673867291330342717089193248145732234824680429421003473403815479782283813729970105371966718523738426182505009855218069971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 147792702451758231488908534872132542659329519164550194898093006564843325906907542987773673674770363547540118971215364629167643726409713275080768302050385742201263275114496 rfl
  have hInt13 : (563495061724696644369527992178634267503413024672336673867291330342717089193248145732234824680429421003473403815479782283813729970105371966718523738426182505009855218069971 : Int) * 1099511627776 < ((1721097467944 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 212192355977640475871306626000912388521331225376489486357460850065748341229441493449523448661216825805149555556435864371345518678642551202671144601424814257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G021082F04AtanPositive.lo) = N3.frac (1721097467944) 1099511627776 := root129_rdn_cert (1721097467944 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1721097467946 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (563495061725024048874686873594845213797649808097950061385732524810397083799727589567332628997511550272895991153034922695613108683656454792554130039595186636885003942743597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 147792704430797019570147088164688403349221896282269460935135841975365506582113451388968547041665841331628854777337982110690388483262840375543080113489727210190240871350271 rfl
  have hInt17 : (563495061725024048874686873594845213797649808097950061385732524810397083799727589567332628997511550272895991153034922695613108683656454792554130039595186636885003942743597 : Int) * 1099511627776 ≤ (1721097467946 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 212192353998601687790068072708356527831438848258770220320418014655226160554235585048328575294321348021060819750313246889822773921789424102208832789985472789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G021082F04AtanPositive.hi) = N3.frac (1721097467946) 1099511627776 := root129_rup_cert (1721097467946 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G021082F04AtanValue.lo = N3.frac (215137183493) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G021082F04AtanValue.hi = N3.frac (860548733973) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1721097467944 : Int) * 137438953472 = (215137183493 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G021082F04AtanPositive.lo) = q11EdgeS000G021082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1721097467946 : Int) * 549755813888 = (860548733973 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G021082F04AtanPositive.hi) = q11EdgeS000G021082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G021082F04 : EV := ⟨⟨((3572160880809 : Rat) / 549755813888), ((446520110115 : Rat) / 68719476736)⟩, ⟨((2124655373413 : Rat) / 1099511627776), ((2124655373445 : Rat) / 1099511627776)⟩, ⟨((215137183493 : Rat) / 137438953472), ((860548733973 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G021082F04AtU_exact : edge q11EdgeS000G021082F04U q11EdgeS000G021082Y = q11EdgeS000G021082F04 := by
  refine q11Edge082_exact q11EdgeS000G021082F04U q11EdgeS000G021082Y q11EdgeS000G021082F04LogArgument q11EdgeS000G021082F04AtanArgument q11EdgeS000G021082F04LogValue q11EdgeS000G021082F04AtanValue q11EdgeS000G021082F04
    q11EdgeS000G021082F04LogArgument_exact q11EdgeS000G021082F04AtanArgument_exact q11EdgeS000G021082F04LogValue_exact q11EdgeS000G021082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F04U = N3.frac (2158619704551542630941) (312584993459824045000) := rfl
  have hBridge5 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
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
  have hInt17 : 0 < (312584993459824045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312584993459824044999 rfl
  have hInt18 : (0 : Int) * 312584993459824045000 ≤ (2158619704551542630941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2158619704551542630941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G021082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62516998691964809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62516998691964808 rfl
  have hInt22 : (0 : Int) * 62516998691964809 ≤ (2360387157500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2360387157500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G021082F04LogValue.lo = N3.frac (2124655373413) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G021082F04LogValue.hi = N3.frac (2124655373445) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2124655373413 : Int) * (1099511627776 : Int) = (2124655373413 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F04LogValue.lo) = N3.frac (2124655373413) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2124655373445 : Int) * (1099511627776 : Int) = (2124655373445 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F04LogValue.hi) = N3.frac (2124655373445) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G021082F04AtanValue.lo = N3.frac (215137183493) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G021082F04AtanValue.hi = N3.frac (860548733973) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2124655373413 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1025143745637 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F04LogValue.lo) - (1 : Rat)) = N3.frac (1025143745637) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2158619704551542630941 : Int) * (1025143745637 : Int) * (343690834977361449776494673920000 : Int) = (2212895489329802710009342269954417 : Int) * 312584993459824045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F04LogValue.lo) - (1 : Rat))) = N3.frac (2212895489329802710009342269954417) (343690834977361449776494673920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268508464826063632637886464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2360387157500000 : Int) * (215137183493 : Int) * (268508464826063632637886464 : Int) = (15868970156799943473359375 : Int) * 62516998691964809 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G021082Y * q11EdgeS000G021082F04AtanValue.lo) = N3.frac (15868970156799943473359375) (268508464826063632637886464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268508464826063632637886464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2212895489329802710009342269954417 : Int) * 268508464826063632637886464 + (15868970156799943473359375 : Int) * 343690834977361449776494673920000) * (343690834977361449776494673920000 : Int) = (2233207771130506637655242269954417 : Int) * 343690834977361449776494673920000 * 268508464826063632637886464 := rfl
  have hBridge57 : ((q11EdgeS000G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F04AtanValue.lo)) = N3.frac (2233207771130506637655242269954417) (343690834977361449776494673920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2124655373445 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1025143745669 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F04LogValue.hi) - (1 : Rat)) = N3.frac (1025143745669) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2158619704551542630941 : Int) * (1025143745669 : Int) * (343690834977361449776494673920000 : Int) = (2212895489398878540554991634144529 : Int) * 312584993459824045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F04LogValue.hi) - (1 : Rat))) = N3.frac (2212895489398878540554991634144529) (343690834977361449776494673920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074033859304254530551545856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2360387157500000 : Int) * (860548733973 : Int) * (1074033859304254530551545856 : Int) = (63475880627273535992109375 : Int) * 62516998691964809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G021082Y * q11EdgeS000G021082F04AtanValue.hi) = N3.frac (63475880627273535992109375) (1074033859304254530551545856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074033859304254530551545856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2212895489398878540554991634144529 : Int) * 1074033859304254530551545856 + (63475880627273535992109375 : Int) * 343690834977361449776494673920000) * (343690834977361449776494673920000 : Int) = (2233207771199606072072466634144529 : Int) * 343690834977361449776494673920000 * 1074033859304254530551545856 := rfl
  have hBridge77 : ((q11EdgeS000G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F04AtanValue.hi)) = N3.frac (2233207771199606072072466634144529) (343690834977361449776494673920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343690834977361449776494673920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7144321761618 : Int) * 343690834977361449776494673920000 ≤ (2233207771130506637655242269954417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 291928883159182988093371388526592 rfl
  have hInt80 : (2233207771130506637655242269954417 : Int) * 1099511627776 < ((7144321761618 : Int)+1) * 343690834977361449776494673920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51761951818178461683123285393407 rfl
  have hBridge81 : (rdn ((q11EdgeS000G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F04AtanValue.lo))) = N3.frac (7144321761618) 1099511627776 := root129_rdn_cert (7144321761618 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343690834977361449776494673920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7144321761840 : Int)-1) * 343690834977361449776494673920000 < (2233207771199606072072466634144529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311885967645621189964737495957503 rfl
  have hInt84 : (2233207771199606072072466634144529 : Int) * 1099511627776 ≤ (7144321761840 : Int) * 343690834977361449776494673920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31804867331740259811757177962496 rfl
  have hBridge85 : (rup ((q11EdgeS000G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F04AtanValue.hi))) = N3.frac (7144321761840) 1099511627776 := root129_rup_cert (7144321761840 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G021082F04.g.lo = N3.frac (3572160880809) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7144321761618 : Int) * 549755813888 = (3572160880809 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F04AtanValue.lo))) = q11EdgeS000G021082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G021082F04.g.hi = N3.frac (446520110115) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7144321761840 : Int) * 68719476736 = (446520110115 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F04AtanValue.hi))) = q11EdgeS000G021082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G021082F04.l.lo = N3.frac (2124655373413) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2124655373413 : Int) * 1099511627776 = (2124655373413 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F04LogValue.lo) = q11EdgeS000G021082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G021082F04.l.hi = N3.frac (2124655373445) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2124655373445 : Int) * 1099511627776 = (2124655373445 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F04LogValue.hi) = q11EdgeS000G021082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G021082F04.a.lo = N3.frac (215137183493) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (215137183493 : Int) * 137438953472 = (215137183493 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G021082F04AtanValue.lo = q11EdgeS000G021082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G021082F04.a.hi = N3.frac (860548733973) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (860548733973 : Int) * 549755813888 = (860548733973 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G021082F04AtanValue.hi = q11EdgeS000G021082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G021082F04_exact : edge (q11EdgeS000G021082X + frequencyEdge 4) q11EdgeS000G021082Y = q11EdgeS000G021082F04 := by
  rw [q11EdgeS000G021082F04U_exact]
  exact q11EdgeS000G021082F04AtU_exact

end Li2Lean.P0.Q11Data
end
