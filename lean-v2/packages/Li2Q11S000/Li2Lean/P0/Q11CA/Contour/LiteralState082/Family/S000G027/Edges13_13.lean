/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G027.Coordinates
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
def q11EdgeS000G027082F04U : Rat := ((2158854913612529968469 : Rat) / 312639066994466405000)
def q11EdgeS000G027082F04LogArgument : Rat := ((4660882438411989631222170688666634134203961 : Rat) / 97743186211170453044118890673624025000000)
def q11EdgeS000G027082F04AtanArgument : Rat := ((2158854913612529968469 : Rat) / 15096369862500000000)
theorem q11EdgeS000G027082F04U_exact : q11EdgeS000G027082X + frequencyEdge 4 = q11EdgeS000G027082F04U := by
  have hBridge1 : q11EdgeS000G027082X = N3.frac (751979112137431145969) (312639066994466405000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751979112137431145969 : Int) * 2 + (9 : Int) * 312639066994466405000) * (312639066994466405000 : Int) = (2158854913612529968469 : Int) * 312639066994466405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G027082X + frequencyEdge 4) = N3.frac (2158854913612529968469) (312639066994466405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G027082F04U = N3.frac (2158854913612529968469) (312639066994466405000) := rfl
  have hInt9 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2158854913612529968469 : Int) * 312639066994466405000 = (2158854913612529968469 : Int) * 312639066994466405000 := rfl
  have hBridge12 : (q11EdgeS000G027082X + frequencyEdge 4) = q11EdgeS000G027082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G027082F04LogArgument_exact : q11EdgeS000G027082F04U ^ 2 + q11EdgeS000G027082Y ^ 2 = q11EdgeS000G027082F04LogArgument := by
  have hBridge1 : q11EdgeS000G027082F04U = N3.frac (2158854913612529968469) (312639066994466405000) := rfl
  have hInt2 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2158854913612529968469 : Int) * (2158854913612529968469 : Int) * (97743186211170453044118890673624025000000 : Int) = (4660654538028964232953264438666634134203961 : Int) * 312639066994466405000 * 312639066994466405000 := rfl
  have hBridge6 : (q11EdgeS000G027082F04U * q11EdgeS000G027082F04U) = N3.frac (4660654538028964232953264438666634134203961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F04U ^ 2) = (q11EdgeS000G027082F04U * q11EdgeS000G027082F04U) := pow_two q11EdgeS000G027082F04U
  have hBridge8 : (q11EdgeS000G027082F04U ^ 2) = N3.frac (4660654538028964232953264438666634134203961) (97743186211170453044118890673624025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt10 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3019273972500000 : Int) * (3019273972500000 : Int) * (3909727448446818121764755626944961 : Int) = (9116015321015930756250000000000 : Int) * 62527813398893281 * 62527813398893281 := rfl
  have hBridge14 : (q11EdgeS000G027082Y * q11EdgeS000G027082Y) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G027082Y ^ 2) = (q11EdgeS000G027082Y * q11EdgeS000G027082Y) := pow_two q11EdgeS000G027082Y
  have hBridge16 : (q11EdgeS000G027082Y ^ 2) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := hBridge15.trans hBridge14
  have hInt17 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4660654538028964232953264438666634134203961 : Int) * 3909727448446818121764755626944961 + (9116015321015930756250000000000 : Int) * 97743186211170453044118890673624025000000) * (97743186211170453044118890673624025000000 : Int) = (4660882438411989631222170688666634134203961 : Int) * 97743186211170453044118890673624025000000 * 3909727448446818121764755626944961 := rfl
  have hBridge21 : ((q11EdgeS000G027082F04U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = N3.frac (4660882438411989631222170688666634134203961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G027082F04LogArgument = N3.frac (4660882438411989631222170688666634134203961) (97743186211170453044118890673624025000000) := rfl
  have hInt23 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4660882438411989631222170688666634134203961 : Int) * 97743186211170453044118890673624025000000 = (4660882438411989631222170688666634134203961 : Int) * 97743186211170453044118890673624025000000 := rfl
  have hBridge26 : ((q11EdgeS000G027082F04U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = q11EdgeS000G027082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G027082F04AtanArgument_exact : q11EdgeS000G027082F04U / q11EdgeS000G027082Y = q11EdgeS000G027082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G027082F04U = N3.frac (2158854913612529968469) (312639066994466405000) := rfl
  have hBridge2 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3019273972500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2158854913612529968469 : Int) * 62527813398893281 * (15096369862500000000 : Int) = (2158854913612529968469 : Int) * 312639066994466405000 * (3019273972500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G027082F04U / q11EdgeS000G027082Y) = N3.frac (2158854913612529968469) (15096369862500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G027082F04AtanArgument = N3.frac (2158854913612529968469) (15096369862500000000) := rfl
  have hInt10 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2158854913612529968469 : Int) * 15096369862500000000 = (2158854913612529968469 : Int) * 15096369862500000000 := rfl
  have hBridge13 : (q11EdgeS000G027082F04U / q11EdgeS000G027082Y) = q11EdgeS000G027082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G027082F04LogK : Int := 6
def q11EdgeS000G027082F04LogDown : Rat := ((409610908329 : Rat) / 549755813888)
def q11EdgeS000G027082F04LogUp : Rat := ((819221816659 : Rat) / 1099511627776)
def q11EdgeS000G027082F04LogY : Rat := ((-140144905559 : Rat) / 959366722217)
theorem q11EdgeS000G027082F04LogK_exact : logRed q11EdgeS000G027082F04LogArgument = q11EdgeS000G027082F04LogK := by
  have hBridge1 : q11EdgeS000G027082F04LogArgument = N3.frac (4660882438411989631222170688666634134203961) (97743186211170453044118890673624025000000) := rfl
  have hInt2 : (97743186211170453044118890673624025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-44140519335400300400770089450700946698359 : Int) * 4660882438411989631222170688666634134203961 + (2104840034048737725260457125938259170135666 : Int) * 97743186211170453044118890673624025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G027082F04LogArgument.num = (4660882438411989631222170688666634134203961 : Int) ∧ q11EdgeS000G027082F04LogArgument.den = (97743186211170453044118890673624025000000 : Nat) := N3.canonical hInt2 (-44140519335400300400770089450700946698359) (2104840034048737725260457125938259170135666) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4660882438411989631222170688666634134203961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4660882438411989631222170688666634134203961 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4660882438411989631222170688666634134203961 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97743186211170453044118890673624025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97743186211170453044118890673624025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97743186211170453044118890673624025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3127781958757454497411804501555968800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4660882438411989631222170688666634134203961 : Int) * 1 * (3127781958757454497411804501555968800000000 : Int) = (4660882438411989631222170688666634134203961 : Int) * 97743186211170453044118890673624025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G027082F04LogArgument / pow2z (5 : Int)) = N3.frac (4660882438411989631222170688666634134203961) (3127781958757454497411804501555968800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3127781958757454497411804501555968800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3127781958757454497411804501555968799999999 rfl
  have hInt41 : (4 : Int) * 3127781958757454497411804501555968800000000 < (4660882438411989631222170688666634134203961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1471519480206150904019294059776027202611882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G027082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G027082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G027082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4660882438411989631222170688666634134203961 : Int) - (Nat.log2 97743186211170453044118890673624025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G027082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G027082F04LogDown_exact : rdn (q11EdgeS000G027082F04LogArgument / pow2z q11EdgeS000G027082F04LogK) = q11EdgeS000G027082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G027082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G027082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F04LogArgument = N3.frac (4660882438411989631222170688666634134203961) (97743186211170453044118890673624025000000) := rfl
  have hInt10 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6255563917514908994823609003111937600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4660882438411989631222170688666634134203961 : Int) * 1 * (6255563917514908994823609003111937600000000 : Int) = (4660882438411989631222170688666634134203961 : Int) * 97743186211170453044118890673624025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F04LogArgument / pow2z q11EdgeS000G027082F04LogK) = N3.frac (4660882438411989631222170688666634134203961) (6255563917514908994823609003111937600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6255563917514908994823609003111937600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819221816658 : Int) * 6255563917514908994823609003111937600000000 ≤ (4660882438411989631222170688666634134203961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4139776400981160398719915919305056296820736 rfl
  have hInt18 : (4660882438411989631222170688666634134203961 : Int) * 1099511627776 < ((819221816658 : Int)+1) * 6255563917514908994823609003111937600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2115787516533748596103693083806881303179263 rfl
  have hBridge19 : (rdn (q11EdgeS000G027082F04LogArgument / pow2z q11EdgeS000G027082F04LogK)) = N3.frac (819221816658) 1099511627776 := root129_rdn_cert (819221816658 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082F04LogDown = N3.frac (409610908329) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819221816658 : Int) * 549755813888 = (409610908329 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G027082F04LogArgument / pow2z q11EdgeS000G027082F04LogK)) = q11EdgeS000G027082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082F04LogUp_exact : rup (q11EdgeS000G027082F04LogArgument / pow2z q11EdgeS000G027082F04LogK) = q11EdgeS000G027082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G027082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G027082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F04LogArgument = N3.frac (4660882438411989631222170688666634134203961) (97743186211170453044118890673624025000000) := rfl
  have hInt10 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6255563917514908994823609003111937600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4660882438411989631222170688666634134203961 : Int) * 1 * (6255563917514908994823609003111937600000000 : Int) = (4660882438411989631222170688666634134203961 : Int) * 97743186211170453044118890673624025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F04LogArgument / pow2z q11EdgeS000G027082F04LogK) = N3.frac (4660882438411989631222170688666634134203961) (6255563917514908994823609003111937600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6255563917514908994823609003111937600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819221816659 : Int)-1) * 6255563917514908994823609003111937600000000 < (4660882438411989631222170688666634134203961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4139776400981160398719915919305056296820735 rfl
  have hInt18 : (4660882438411989631222170688666634134203961 : Int) * 1099511627776 ≤ (819221816659 : Int) * 6255563917514908994823609003111937600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2115787516533748596103693083806881303179264 rfl
  have hBridge19 : (rup (q11EdgeS000G027082F04LogArgument / pow2z q11EdgeS000G027082F04LogK)) = N3.frac (819221816659) 1099511627776 := root129_rup_cert (819221816659 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082F04LogUp = N3.frac (819221816659) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819221816659 : Int) * 1099511627776 = (819221816659 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G027082F04LogArgument / pow2z q11EdgeS000G027082F04LogK)) = q11EdgeS000G027082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082F04LogY_exact : logCoordinate q11EdgeS000G027082F04LogDown = q11EdgeS000G027082F04LogY := by
  have hBridge1 : q11EdgeS000G027082F04LogDown = N3.frac (409610908329) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409610908329 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140144905559 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G027082F04LogDown - (1 : Rat)) = N3.frac (-140144905559) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409610908329 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (959366722217 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G027082F04LogDown + (1 : Rat)) = N3.frac (959366722217) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140144905559 : Int) * 549755813888 * (959366722217 : Int) = (-140144905559 : Int) * 549755813888 * (959366722217 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G027082F04LogDown - (1 : Rat)) / (q11EdgeS000G027082F04LogDown + (1 : Rat))) = N3.frac (-140144905559) (959366722217) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G027082F04LogDown = ((q11EdgeS000G027082F04LogDown - (1 : Rat)) / (q11EdgeS000G027082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G027082F04LogDown = N3.frac (-140144905559) (959366722217) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G027082F04LogY = N3.frac (-140144905559) (959366722217) := rfl
  have hInt23 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140144905559 : Int) * 959366722217 = (-140144905559 : Int) * 959366722217 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G027082F04LogDown = q11EdgeS000G027082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G027082F04LogH0 : Rat := ((2304983923548906706415428648678884661291806012084683264782779720141349081273403265525686666821911600171175591026806463358252 : Rat) / 2288493789047313886179891511651823969411975948241148369789506763507536190169100577746530476690790043640627365789496844365785)
def q11EdgeS000G027082F04LogH1 : Rat := ((839594466253875961025723369147541376253054067152050597309394274170690529308028138892555039334867107 : Rat) / 2486454052527075618168164619809609913540094784671870650680942352882274395879276553775549710876165065)
def q11EdgeS000G027082F04LogH2 : Rat := ((548682409544401757620200423066894765291839525402091440378732636614976010592 : Rat) / 2701538358949200119005064438270183765581184590051382812295535133618736742585)
def q11EdgeS000G027082F04LogH3 : Rat := ((85279880214176118106084021889138822653989676779215 : Rat) / 587045595912491860913687820169987764075903169319253)
def q11EdgeS000G027082F04LogH4 : Rat := ((10300994935658564117268308 : Rat) / 91118066262041653698113811)
def q11EdgeS000G027082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082F04LogP1 : Rat := ((19640594554141029102481 : Rat) / 920384507697390441395089)
def q11EdgeS000G027082F04LogP2 : Rat := ((385752954440154249760307562184694596400355361 : Rat) / 847107642009367764666216190721483065044593317921)
def q11EdgeS000G027082F04LogP3 : Rat := ((7576417376221106069706341548880623117087472081406736643911286750641 : Rat) / 779664750057489211834073430958205992952722825411654491282982722545089969)
def q11EdgeS000G027082F04LogP4 : Rat := ((148805341859307720315120631704628477961467382172119063149726192850569923472942727081440321 : Rat) / 717591357150671174074506383783437204484875839732141601928121891163715554366313579733203379762241)
def q11EdgeS000G027082F04LogP5 : Rat := ((2922625386949013329638109990483001454025854795478817195747584921629933820657488687126367050396823895063394536401 : Rat) / 660459967979022766574283264545980943553239811902207321728573380521655466138268565006213701786663793258478316245165034449)
def q11EdgeS000G027082F04LogP6 : Rat := ((57402100258705109112973274550720798236005262218024325123136775776181146192706683298041487446685745496426809585204640418219832113910881 : Rat) / 607877122482207123947924815536646840507351768238782902429686775663097129702803950953989467842786504841938404591950542734832928622154310304420961)
theorem q11EdgeS000G027082F04LogH6_exact : hsum (q11EdgeS000G027082F04LogY ^ 2) 6 0 = q11EdgeS000G027082F04LogH6 := by
  have hBridge1 : q11EdgeS000G027082F04LogY = N3.frac (-140144905559) (959366722217) := rfl
  have hInt2 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140144905559 : Int) * (-140144905559 : Int) * (920384507697390441395089 : Int) = (19640594554141029102481 : Int) * 959366722217 * 959366722217 := rfl
  have hBridge6 : (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) = N3.frac (19640594554141029102481) (920384507697390441395089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F04LogY ^ 2) = (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) := pow_two q11EdgeS000G027082F04LogY
  have hBridge8 : (q11EdgeS000G027082F04LogY ^ 2) = N3.frac (19640594554141029102481) (920384507697390441395089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G027082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G027082F04LogH5_exact : hsum (q11EdgeS000G027082F04LogY ^ 2) 5 1 = q11EdgeS000G027082F04LogH5 := by
  have hBridge1 : q11EdgeS000G027082F04LogY = N3.frac (-140144905559) (959366722217) := rfl
  have hInt2 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140144905559 : Int) * (-140144905559 : Int) * (920384507697390441395089 : Int) = (19640594554141029102481 : Int) * 959366722217 * 959366722217 := rfl
  have hBridge6 : (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) = N3.frac (19640594554141029102481) (920384507697390441395089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F04LogY ^ 2) = (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) := pow_two q11EdgeS000G027082F04LogY
  have hBridge8 : (q11EdgeS000G027082F04LogY ^ 2) = N3.frac (19640594554141029102481) (920384507697390441395089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19640594554141029102481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 920384507697390441395089 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G027082F04LogY ^ 2) * q11EdgeS000G027082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082F04LogY ^ 2) * q11EdgeS000G027082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082F04LogY ^ 2) * q11EdgeS000G027082F04LogH6)) = q11EdgeS000G027082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F04LogY ^ 2) 5 0 q11EdgeS000G027082F04LogH6 q11EdgeS000G027082F04LogH5 q11EdgeS000G027082F04LogH6_exact hBridge32
theorem q11EdgeS000G027082F04LogH4_exact : hsum (q11EdgeS000G027082F04LogY ^ 2) 4 2 = q11EdgeS000G027082F04LogH4 := by
  have hBridge1 : q11EdgeS000G027082F04LogY = N3.frac (-140144905559) (959366722217) := rfl
  have hInt2 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140144905559 : Int) * (-140144905559 : Int) * (920384507697390441395089 : Int) = (19640594554141029102481 : Int) * 959366722217 * 959366722217 := rfl
  have hBridge6 : (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) = N3.frac (19640594554141029102481) (920384507697390441395089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F04LogY ^ 2) = (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) := pow_two q11EdgeS000G027082F04LogY
  have hBridge8 : (q11EdgeS000G027082F04LogY ^ 2) = N3.frac (19640594554141029102481) (920384507697390441395089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F04LogH4 = N3.frac (10300994935658564117268308) (91118066262041653698113811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10124229584671294855345979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19640594554141029102481 : Int) * (1 : Int) * (10124229584671294855345979 : Int) = (19640594554141029102481 : Int) * 920384507697390441395089 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G027082F04LogY ^ 2) * q11EdgeS000G027082F04LogH5) = N3.frac (19640594554141029102481) (10124229584671294855345979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10124229584671294855345979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91118066262041653698113811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10124229584671294855345979 + (19640594554141029102481 : Int) * 9) * (91118066262041653698113811 : Int) = (10300994935658564117268308 : Int) * 9 * 10124229584671294855345979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082F04LogY ^ 2) * q11EdgeS000G027082F04LogH5)) = N3.frac (10300994935658564117268308) (91118066262041653698113811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91118066262041653698113811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91118066262041653698113811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10300994935658564117268308 : Int) * 91118066262041653698113811 = (10300994935658564117268308 : Int) * 91118066262041653698113811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082F04LogY ^ 2) * q11EdgeS000G027082F04LogH5)) = q11EdgeS000G027082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F04LogY ^ 2) 4 1 q11EdgeS000G027082F04LogH5 q11EdgeS000G027082F04LogH4 q11EdgeS000G027082F04LogH5_exact hBridge32
theorem q11EdgeS000G027082F04LogH3_exact : hsum (q11EdgeS000G027082F04LogY ^ 2) 3 3 = q11EdgeS000G027082F04LogH3 := by
  have hBridge1 : q11EdgeS000G027082F04LogY = N3.frac (-140144905559) (959366722217) := rfl
  have hInt2 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140144905559 : Int) * (-140144905559 : Int) * (920384507697390441395089 : Int) = (19640594554141029102481 : Int) * 959366722217 * 959366722217 := rfl
  have hBridge6 : (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) = N3.frac (19640594554141029102481) (920384507697390441395089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F04LogY ^ 2) = (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) := pow_two q11EdgeS000G027082F04LogY
  have hBridge8 : (q11EdgeS000G027082F04LogY ^ 2) = N3.frac (19640594554141029102481) (920384507697390441395089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F04LogH3 = N3.frac (85279880214176118106084021889138822653989676779215) (587045595912491860913687820169987764075903169319253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F04LogH4 = N3.frac (10300994935658564117268308) (91118066262041653698113811) := rfl
  have hInt19 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91118066262041653698113811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83863656558927408701955402881426823439414738474179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19640594554141029102481 : Int) * (10300994935658564117268308 : Int) * (83863656558927408701955402881426823439414738474179 : Int) = (202317665035529914875517001101714173510705472148 : Int) * 920384507697390441395089 * 91118066262041653698113811 := rfl
  have hBridge23 : ((q11EdgeS000G027082F04LogY ^ 2) * q11EdgeS000G027082F04LogH4) = N3.frac (202317665035529914875517001101714173510705472148) (83863656558927408701955402881426823439414738474179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83863656558927408701955402881426823439414738474179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (587045595912491860913687820169987764075903169319253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83863656558927408701955402881426823439414738474179 + (202317665035529914875517001101714173510705472148 : Int) * 7) * (587045595912491860913687820169987764075903169319253 : Int) = (85279880214176118106084021889138822653989676779215 : Int) * 7 * 83863656558927408701955402881426823439414738474179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082F04LogY ^ 2) * q11EdgeS000G027082F04LogH4)) = N3.frac (85279880214176118106084021889138822653989676779215) (587045595912491860913687820169987764075903169319253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (587045595912491860913687820169987764075903169319253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (587045595912491860913687820169987764075903169319253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85279880214176118106084021889138822653989676779215 : Int) * 587045595912491860913687820169987764075903169319253 = (85279880214176118106084021889138822653989676779215 : Int) * 587045595912491860913687820169987764075903169319253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082F04LogY ^ 2) * q11EdgeS000G027082F04LogH4)) = q11EdgeS000G027082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F04LogY ^ 2) 3 2 q11EdgeS000G027082F04LogH4 q11EdgeS000G027082F04LogH3 q11EdgeS000G027082F04LogH4_exact hBridge32
theorem q11EdgeS000G027082F04LogH2_exact : hsum (q11EdgeS000G027082F04LogY ^ 2) 2 4 = q11EdgeS000G027082F04LogH2 := by
  have hBridge1 : q11EdgeS000G027082F04LogY = N3.frac (-140144905559) (959366722217) := rfl
  have hInt2 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140144905559 : Int) * (-140144905559 : Int) * (920384507697390441395089 : Int) = (19640594554141029102481 : Int) * 959366722217 * 959366722217 := rfl
  have hBridge6 : (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) = N3.frac (19640594554141029102481) (920384507697390441395089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F04LogY ^ 2) = (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) := pow_two q11EdgeS000G027082F04LogY
  have hBridge8 : (q11EdgeS000G027082F04LogY ^ 2) = N3.frac (19640594554141029102481) (920384507697390441395089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F04LogH2 = N3.frac (548682409544401757620200423066894765291839525402091440378732636614976010592) (2701538358949200119005064438270183765581184590051382812295535133618736742585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F04LogH3 = N3.frac (85279880214176118106084021889138822653989676779215) (587045595912491860913687820169987764075903169319253) := rfl
  have hInt19 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (587045595912491860913687820169987764075903169319253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (540307671789840023801012887654036753116236918010276562459107026723747348517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19640594554141029102481 : Int) * (85279880214176118106084021889138822653989676779215 : Int) * (540307671789840023801012887654036753116236918010276562459107026723747348517 : Int) = (1674947550912346763837507082571602435120521478362975583925121978245732415 : Int) * 920384507697390441395089 * 587045595912491860913687820169987764075903169319253 := rfl
  have hBridge23 : ((q11EdgeS000G027082F04LogY ^ 2) * q11EdgeS000G027082F04LogH3) = N3.frac (1674947550912346763837507082571602435120521478362975583925121978245732415) (540307671789840023801012887654036753116236918010276562459107026723747348517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (540307671789840023801012887654036753116236918010276562459107026723747348517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2701538358949200119005064438270183765581184590051382812295535133618736742585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 540307671789840023801012887654036753116236918010276562459107026723747348517 + (1674947550912346763837507082571602435120521478362975583925121978245732415 : Int) * 5) * (2701538358949200119005064438270183765581184590051382812295535133618736742585 : Int) = (548682409544401757620200423066894765291839525402091440378732636614976010592 : Int) * 5 * 540307671789840023801012887654036753116236918010276562459107026723747348517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082F04LogY ^ 2) * q11EdgeS000G027082F04LogH3)) = N3.frac (548682409544401757620200423066894765291839525402091440378732636614976010592) (2701538358949200119005064438270183765581184590051382812295535133618736742585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2701538358949200119005064438270183765581184590051382812295535133618736742585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2701538358949200119005064438270183765581184590051382812295535133618736742585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (548682409544401757620200423066894765291839525402091440378732636614976010592 : Int) * 2701538358949200119005064438270183765581184590051382812295535133618736742585 = (548682409544401757620200423066894765291839525402091440378732636614976010592 : Int) * 2701538358949200119005064438270183765581184590051382812295535133618736742585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082F04LogY ^ 2) * q11EdgeS000G027082F04LogH3)) = q11EdgeS000G027082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F04LogY ^ 2) 2 3 q11EdgeS000G027082F04LogH3 q11EdgeS000G027082F04LogH2 q11EdgeS000G027082F04LogH3_exact hBridge32
theorem q11EdgeS000G027082F04LogH1_exact : hsum (q11EdgeS000G027082F04LogY ^ 2) 1 5 = q11EdgeS000G027082F04LogH1 := by
  have hBridge1 : q11EdgeS000G027082F04LogY = N3.frac (-140144905559) (959366722217) := rfl
  have hInt2 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140144905559 : Int) * (-140144905559 : Int) * (920384507697390441395089 : Int) = (19640594554141029102481 : Int) * 959366722217 * 959366722217 := rfl
  have hBridge6 : (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) = N3.frac (19640594554141029102481) (920384507697390441395089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F04LogY ^ 2) = (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) := pow_two q11EdgeS000G027082F04LogY
  have hBridge8 : (q11EdgeS000G027082F04LogY ^ 2) = N3.frac (19640594554141029102481) (920384507697390441395089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F04LogH1 = N3.frac (839594466253875961025723369147541376253054067152050597309394274170690529308028138892555039334867107) (2486454052527075618168164619809609913540094784671870650680942352882274395879276553775549710876165065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F04LogH2 = N3.frac (548682409544401757620200423066894765291839525402091440378732636614976010592) (2701538358949200119005064438270183765581184590051382812295535133618736742585) := rfl
  have hInt19 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2701538358949200119005064438270183765581184590051382812295535133618736742585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2486454052527075618168164619809609913540094784671870650680942352882274395879276553775549710876165065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19640594554141029102481 : Int) * (548682409544401757620200423066894765291839525402091440378732636614976010592 : Int) * (2486454052527075618168164619809609913540094784671870650680942352882274395879276553775549710876165065 : Int) = (10776448744850754969668495877671405073022472261427047082413489876599064014935954300705135709478752 : Int) * 920384507697390441395089 * 2701538358949200119005064438270183765581184590051382812295535133618736742585 := rfl
  have hBridge23 : ((q11EdgeS000G027082F04LogY ^ 2) * q11EdgeS000G027082F04LogH2) = N3.frac (10776448744850754969668495877671405073022472261427047082413489876599064014935954300705135709478752) (2486454052527075618168164619809609913540094784671870650680942352882274395879276553775549710876165065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2486454052527075618168164619809609913540094784671870650680942352882274395879276553775549710876165065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2486454052527075618168164619809609913540094784671870650680942352882274395879276553775549710876165065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2486454052527075618168164619809609913540094784671870650680942352882274395879276553775549710876165065 + (10776448744850754969668495877671405073022472261427047082413489876599064014935954300705135709478752 : Int) * 3) * (2486454052527075618168164619809609913540094784671870650680942352882274395879276553775549710876165065 : Int) = (839594466253875961025723369147541376253054067152050597309394274170690529308028138892555039334867107 : Int) * 3 * 2486454052527075618168164619809609913540094784671870650680942352882274395879276553775549710876165065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082F04LogY ^ 2) * q11EdgeS000G027082F04LogH2)) = N3.frac (839594466253875961025723369147541376253054067152050597309394274170690529308028138892555039334867107) (2486454052527075618168164619809609913540094784671870650680942352882274395879276553775549710876165065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2486454052527075618168164619809609913540094784671870650680942352882274395879276553775549710876165065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2486454052527075618168164619809609913540094784671870650680942352882274395879276553775549710876165065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (839594466253875961025723369147541376253054067152050597309394274170690529308028138892555039334867107 : Int) * 2486454052527075618168164619809609913540094784671870650680942352882274395879276553775549710876165065 = (839594466253875961025723369147541376253054067152050597309394274170690529308028138892555039334867107 : Int) * 2486454052527075618168164619809609913540094784671870650680942352882274395879276553775549710876165065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082F04LogY ^ 2) * q11EdgeS000G027082F04LogH2)) = q11EdgeS000G027082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F04LogY ^ 2) 1 4 q11EdgeS000G027082F04LogH2 q11EdgeS000G027082F04LogH1 q11EdgeS000G027082F04LogH2_exact hBridge32
theorem q11EdgeS000G027082F04LogH0_exact : hsum (q11EdgeS000G027082F04LogY ^ 2) 0 6 = q11EdgeS000G027082F04LogH0 := by
  have hBridge1 : q11EdgeS000G027082F04LogY = N3.frac (-140144905559) (959366722217) := rfl
  have hInt2 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140144905559 : Int) * (-140144905559 : Int) * (920384507697390441395089 : Int) = (19640594554141029102481 : Int) * 959366722217 * 959366722217 := rfl
  have hBridge6 : (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) = N3.frac (19640594554141029102481) (920384507697390441395089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F04LogY ^ 2) = (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) := pow_two q11EdgeS000G027082F04LogY
  have hBridge8 : (q11EdgeS000G027082F04LogY ^ 2) = N3.frac (19640594554141029102481) (920384507697390441395089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F04LogH0 = N3.frac (2304983923548906706415428648678884661291806012084683264782779720141349081273403265525686666821911600171175591026806463358252) (2288493789047313886179891511651823969411975948241148369789506763507536190169100577746530476690790043640627365789496844365785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F04LogH1 = N3.frac (839594466253875961025723369147541376253054067152050597309394274170690529308028138892555039334867107) (2486454052527075618168164619809609913540094784671870650680942352882274395879276553775549710876165065) := rfl
  have hInt19 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2486454052527075618168164619809609913540094784671870650680942352882274395879276553775549710876165065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2288493789047313886179891511651823969411975948241148369789506763507536190169100577746530476690790043640627365789496844365785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19640594554141029102481 : Int) * (839594466253875961025723369147541376253054067152050597309394274170690529308028138892555039334867107 : Int) * (2288493789047313886179891511651823969411975948241148369789506763507536190169100577746530476690790043640627365789496844365785 : Int) = (16490134501592820235537137027060691879830063843534894993272956633812891104302687779156190131121556530548225237309618992467 : Int) * 920384507697390441395089 * 2486454052527075618168164619809609913540094784671870650680942352882274395879276553775549710876165065 := rfl
  have hBridge23 : ((q11EdgeS000G027082F04LogY ^ 2) * q11EdgeS000G027082F04LogH1) = N3.frac (16490134501592820235537137027060691879830063843534894993272956633812891104302687779156190131121556530548225237309618992467) (2288493789047313886179891511651823969411975948241148369789506763507536190169100577746530476690790043640627365789496844365785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2288493789047313886179891511651823969411975948241148369789506763507536190169100577746530476690790043640627365789496844365785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2288493789047313886179891511651823969411975948241148369789506763507536190169100577746530476690790043640627365789496844365785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2288493789047313886179891511651823969411975948241148369789506763507536190169100577746530476690790043640627365789496844365785 + (16490134501592820235537137027060691879830063843534894993272956633812891104302687779156190131121556530548225237309618992467 : Int) * 1) * (2288493789047313886179891511651823969411975948241148369789506763507536190169100577746530476690790043640627365789496844365785 : Int) = (2304983923548906706415428648678884661291806012084683264782779720141349081273403265525686666821911600171175591026806463358252 : Int) * 1 * 2288493789047313886179891511651823969411975948241148369789506763507536190169100577746530476690790043640627365789496844365785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082F04LogY ^ 2) * q11EdgeS000G027082F04LogH1)) = N3.frac (2304983923548906706415428648678884661291806012084683264782779720141349081273403265525686666821911600171175591026806463358252) (2288493789047313886179891511651823969411975948241148369789506763507536190169100577746530476690790043640627365789496844365785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2288493789047313886179891511651823969411975948241148369789506763507536190169100577746530476690790043640627365789496844365785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2288493789047313886179891511651823969411975948241148369789506763507536190169100577746530476690790043640627365789496844365785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2304983923548906706415428648678884661291806012084683264782779720141349081273403265525686666821911600171175591026806463358252 : Int) * 2288493789047313886179891511651823969411975948241148369789506763507536190169100577746530476690790043640627365789496844365785 = (2304983923548906706415428648678884661291806012084683264782779720141349081273403265525686666821911600171175591026806463358252 : Int) * 2288493789047313886179891511651823969411975948241148369789506763507536190169100577746530476690790043640627365789496844365785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082F04LogY ^ 2) * q11EdgeS000G027082F04LogH1)) = q11EdgeS000G027082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F04LogY ^ 2) 0 5 q11EdgeS000G027082F04LogH1 q11EdgeS000G027082F04LogH0 q11EdgeS000G027082F04LogH1_exact hBridge32
theorem q11EdgeS000G027082F04LogP0_exact : (q11EdgeS000G027082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G027082F04LogP0 := by
  have hBridge1 : q11EdgeS000G027082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G027082F04LogP1_exact : (q11EdgeS000G027082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G027082F04LogP1 := by
  have hBridge1 : q11EdgeS000G027082F04LogP1 = N3.frac (19640594554141029102481) (920384507697390441395089) := rfl
  have hBridge2 : q11EdgeS000G027082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082F04LogY = N3.frac (-140144905559) (959366722217) := rfl
  have hInt4 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140144905559 : Int) * (-140144905559 : Int) * (920384507697390441395089 : Int) = (19640594554141029102481 : Int) * 959366722217 * 959366722217 := rfl
  have hBridge8 : (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) = N3.frac (19640594554141029102481) (920384507697390441395089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F04LogY ^ 2) = (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) := pow_two q11EdgeS000G027082F04LogY
  have hBridge10 : (q11EdgeS000G027082F04LogY ^ 2) = N3.frac (19640594554141029102481) (920384507697390441395089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19640594554141029102481 : Int) * (920384507697390441395089 : Int) = (19640594554141029102481 : Int) * 1 * 920384507697390441395089 := rfl
  have hBridge15 : (q11EdgeS000G027082F04LogP0 * (q11EdgeS000G027082F04LogY ^ 2)) = N3.frac (19640594554141029102481) (920384507697390441395089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19640594554141029102481 : Int) * 920384507697390441395089 = (19640594554141029102481 : Int) * 920384507697390441395089 := rfl
  have hBridge19 : (q11EdgeS000G027082F04LogP0 * (q11EdgeS000G027082F04LogY ^ 2)) = q11EdgeS000G027082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F04LogY ^ 2) 0 q11EdgeS000G027082F04LogP0 q11EdgeS000G027082F04LogP1 q11EdgeS000G027082F04LogP0_exact hBridge19
theorem q11EdgeS000G027082F04LogP2_exact : (q11EdgeS000G027082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G027082F04LogP2 := by
  have hBridge1 : q11EdgeS000G027082F04LogP2 = N3.frac (385752954440154249760307562184694596400355361) (847107642009367764666216190721483065044593317921) := rfl
  have hBridge2 : q11EdgeS000G027082F04LogP1 = N3.frac (19640594554141029102481) (920384507697390441395089) := rfl
  have hBridge3 : q11EdgeS000G027082F04LogY = N3.frac (-140144905559) (959366722217) := rfl
  have hInt4 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140144905559 : Int) * (-140144905559 : Int) * (920384507697390441395089 : Int) = (19640594554141029102481 : Int) * 959366722217 * 959366722217 := rfl
  have hBridge8 : (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) = N3.frac (19640594554141029102481) (920384507697390441395089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F04LogY ^ 2) = (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) := pow_two q11EdgeS000G027082F04LogY
  have hBridge10 : (q11EdgeS000G027082F04LogY ^ 2) = N3.frac (19640594554141029102481) (920384507697390441395089) := hBridge9.trans hBridge8
  have hInt11 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (847107642009367764666216190721483065044593317921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19640594554141029102481 : Int) * (19640594554141029102481 : Int) * (847107642009367764666216190721483065044593317921 : Int) = (385752954440154249760307562184694596400355361 : Int) * 920384507697390441395089 * 920384507697390441395089 := rfl
  have hBridge15 : (q11EdgeS000G027082F04LogP1 * (q11EdgeS000G027082F04LogY ^ 2)) = N3.frac (385752954440154249760307562184694596400355361) (847107642009367764666216190721483065044593317921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (847107642009367764666216190721483065044593317921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (847107642009367764666216190721483065044593317921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (385752954440154249760307562184694596400355361 : Int) * 847107642009367764666216190721483065044593317921 = (385752954440154249760307562184694596400355361 : Int) * 847107642009367764666216190721483065044593317921 := rfl
  have hBridge19 : (q11EdgeS000G027082F04LogP1 * (q11EdgeS000G027082F04LogY ^ 2)) = q11EdgeS000G027082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F04LogY ^ 2) 1 q11EdgeS000G027082F04LogP1 q11EdgeS000G027082F04LogP2 q11EdgeS000G027082F04LogP1_exact hBridge19
theorem q11EdgeS000G027082F04LogP3_exact : (q11EdgeS000G027082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G027082F04LogP3 := by
  have hBridge1 : q11EdgeS000G027082F04LogP3 = N3.frac (7576417376221106069706341548880623117087472081406736643911286750641) (779664750057489211834073430958205992952722825411654491282982722545089969) := rfl
  have hBridge2 : q11EdgeS000G027082F04LogP2 = N3.frac (385752954440154249760307562184694596400355361) (847107642009367764666216190721483065044593317921) := rfl
  have hBridge3 : q11EdgeS000G027082F04LogY = N3.frac (-140144905559) (959366722217) := rfl
  have hInt4 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140144905559 : Int) * (-140144905559 : Int) * (920384507697390441395089 : Int) = (19640594554141029102481 : Int) * 959366722217 * 959366722217 := rfl
  have hBridge8 : (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) = N3.frac (19640594554141029102481) (920384507697390441395089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F04LogY ^ 2) = (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) := pow_two q11EdgeS000G027082F04LogY
  have hBridge10 : (q11EdgeS000G027082F04LogY ^ 2) = N3.frac (19640594554141029102481) (920384507697390441395089) := hBridge9.trans hBridge8
  have hInt11 : (847107642009367764666216190721483065044593317921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (779664750057489211834073430958205992952722825411654491282982722545089969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (385752954440154249760307562184694596400355361 : Int) * (19640594554141029102481 : Int) * (779664750057489211834073430958205992952722825411654491282982722545089969 : Int) = (7576417376221106069706341548880623117087472081406736643911286750641 : Int) * 847107642009367764666216190721483065044593317921 * 920384507697390441395089 := rfl
  have hBridge15 : (q11EdgeS000G027082F04LogP2 * (q11EdgeS000G027082F04LogY ^ 2)) = N3.frac (7576417376221106069706341548880623117087472081406736643911286750641) (779664750057489211834073430958205992952722825411654491282982722545089969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (779664750057489211834073430958205992952722825411654491282982722545089969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (779664750057489211834073430958205992952722825411654491282982722545089969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7576417376221106069706341548880623117087472081406736643911286750641 : Int) * 779664750057489211834073430958205992952722825411654491282982722545089969 = (7576417376221106069706341548880623117087472081406736643911286750641 : Int) * 779664750057489211834073430958205992952722825411654491282982722545089969 := rfl
  have hBridge19 : (q11EdgeS000G027082F04LogP2 * (q11EdgeS000G027082F04LogY ^ 2)) = q11EdgeS000G027082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F04LogY ^ 2) 2 q11EdgeS000G027082F04LogP2 q11EdgeS000G027082F04LogP3 q11EdgeS000G027082F04LogP2_exact hBridge19
theorem q11EdgeS000G027082F04LogP4_exact : (q11EdgeS000G027082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G027082F04LogP4 := by
  have hBridge1 : q11EdgeS000G027082F04LogP4 = N3.frac (148805341859307720315120631704628477961467382172119063149726192850569923472942727081440321) (717591357150671174074506383783437204484875839732141601928121891163715554366313579733203379762241) := rfl
  have hBridge2 : q11EdgeS000G027082F04LogP3 = N3.frac (7576417376221106069706341548880623117087472081406736643911286750641) (779664750057489211834073430958205992952722825411654491282982722545089969) := rfl
  have hBridge3 : q11EdgeS000G027082F04LogY = N3.frac (-140144905559) (959366722217) := rfl
  have hInt4 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140144905559 : Int) * (-140144905559 : Int) * (920384507697390441395089 : Int) = (19640594554141029102481 : Int) * 959366722217 * 959366722217 := rfl
  have hBridge8 : (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) = N3.frac (19640594554141029102481) (920384507697390441395089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F04LogY ^ 2) = (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) := pow_two q11EdgeS000G027082F04LogY
  have hBridge10 : (q11EdgeS000G027082F04LogY ^ 2) = N3.frac (19640594554141029102481) (920384507697390441395089) := hBridge9.trans hBridge8
  have hInt11 : (779664750057489211834073430958205992952722825411654491282982722545089969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (717591357150671174074506383783437204484875839732141601928121891163715554366313579733203379762241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7576417376221106069706341548880623117087472081406736643911286750641 : Int) * (19640594554141029102481 : Int) * (717591357150671174074506383783437204484875839732141601928121891163715554366313579733203379762241 : Int) = (148805341859307720315120631704628477961467382172119063149726192850569923472942727081440321 : Int) * 779664750057489211834073430958205992952722825411654491282982722545089969 * 920384507697390441395089 := rfl
  have hBridge15 : (q11EdgeS000G027082F04LogP3 * (q11EdgeS000G027082F04LogY ^ 2)) = N3.frac (148805341859307720315120631704628477961467382172119063149726192850569923472942727081440321) (717591357150671174074506383783437204484875839732141601928121891163715554366313579733203379762241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (717591357150671174074506383783437204484875839732141601928121891163715554366313579733203379762241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (717591357150671174074506383783437204484875839732141601928121891163715554366313579733203379762241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (148805341859307720315120631704628477961467382172119063149726192850569923472942727081440321 : Int) * 717591357150671174074506383783437204484875839732141601928121891163715554366313579733203379762241 = (148805341859307720315120631704628477961467382172119063149726192850569923472942727081440321 : Int) * 717591357150671174074506383783437204484875839732141601928121891163715554366313579733203379762241 := rfl
  have hBridge19 : (q11EdgeS000G027082F04LogP3 * (q11EdgeS000G027082F04LogY ^ 2)) = q11EdgeS000G027082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F04LogY ^ 2) 3 q11EdgeS000G027082F04LogP3 q11EdgeS000G027082F04LogP4 q11EdgeS000G027082F04LogP3_exact hBridge19
theorem q11EdgeS000G027082F04LogP5_exact : (q11EdgeS000G027082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G027082F04LogP5 := by
  have hBridge1 : q11EdgeS000G027082F04LogP5 = N3.frac (2922625386949013329638109990483001454025854795478817195747584921629933820657488687126367050396823895063394536401) (660459967979022766574283264545980943553239811902207321728573380521655466138268565006213701786663793258478316245165034449) := rfl
  have hBridge2 : q11EdgeS000G027082F04LogP4 = N3.frac (148805341859307720315120631704628477961467382172119063149726192850569923472942727081440321) (717591357150671174074506383783437204484875839732141601928121891163715554366313579733203379762241) := rfl
  have hBridge3 : q11EdgeS000G027082F04LogY = N3.frac (-140144905559) (959366722217) := rfl
  have hInt4 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140144905559 : Int) * (-140144905559 : Int) * (920384507697390441395089 : Int) = (19640594554141029102481 : Int) * 959366722217 * 959366722217 := rfl
  have hBridge8 : (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) = N3.frac (19640594554141029102481) (920384507697390441395089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F04LogY ^ 2) = (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) := pow_two q11EdgeS000G027082F04LogY
  have hBridge10 : (q11EdgeS000G027082F04LogY ^ 2) = N3.frac (19640594554141029102481) (920384507697390441395089) := hBridge9.trans hBridge8
  have hInt11 : (717591357150671174074506383783437204484875839732141601928121891163715554366313579733203379762241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (660459967979022766574283264545980943553239811902207321728573380521655466138268565006213701786663793258478316245165034449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148805341859307720315120631704628477961467382172119063149726192850569923472942727081440321 : Int) * (19640594554141029102481 : Int) * (660459967979022766574283264545980943553239811902207321728573380521655466138268565006213701786663793258478316245165034449 : Int) = (2922625386949013329638109990483001454025854795478817195747584921629933820657488687126367050396823895063394536401 : Int) * 717591357150671174074506383783437204484875839732141601928121891163715554366313579733203379762241 * 920384507697390441395089 := rfl
  have hBridge15 : (q11EdgeS000G027082F04LogP4 * (q11EdgeS000G027082F04LogY ^ 2)) = N3.frac (2922625386949013329638109990483001454025854795478817195747584921629933820657488687126367050396823895063394536401) (660459967979022766574283264545980943553239811902207321728573380521655466138268565006213701786663793258478316245165034449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (660459967979022766574283264545980943553239811902207321728573380521655466138268565006213701786663793258478316245165034449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (660459967979022766574283264545980943553239811902207321728573380521655466138268565006213701786663793258478316245165034449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2922625386949013329638109990483001454025854795478817195747584921629933820657488687126367050396823895063394536401 : Int) * 660459967979022766574283264545980943553239811902207321728573380521655466138268565006213701786663793258478316245165034449 = (2922625386949013329638109990483001454025854795478817195747584921629933820657488687126367050396823895063394536401 : Int) * 660459967979022766574283264545980943553239811902207321728573380521655466138268565006213701786663793258478316245165034449 := rfl
  have hBridge19 : (q11EdgeS000G027082F04LogP4 * (q11EdgeS000G027082F04LogY ^ 2)) = q11EdgeS000G027082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F04LogY ^ 2) 4 q11EdgeS000G027082F04LogP4 q11EdgeS000G027082F04LogP5 q11EdgeS000G027082F04LogP4_exact hBridge19
theorem q11EdgeS000G027082F04LogP6_exact : (q11EdgeS000G027082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G027082F04LogP6 := by
  have hBridge1 : q11EdgeS000G027082F04LogP6 = N3.frac (57402100258705109112973274550720798236005262218024325123136775776181146192706683298041487446685745496426809585204640418219832113910881) (607877122482207123947924815536646840507351768238782902429686775663097129702803950953989467842786504841938404591950542734832928622154310304420961) := rfl
  have hBridge2 : q11EdgeS000G027082F04LogP5 = N3.frac (2922625386949013329638109990483001454025854795478817195747584921629933820657488687126367050396823895063394536401) (660459967979022766574283264545980943553239811902207321728573380521655466138268565006213701786663793258478316245165034449) := rfl
  have hBridge3 : q11EdgeS000G027082F04LogY = N3.frac (-140144905559) (959366722217) := rfl
  have hInt4 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140144905559 : Int) * (-140144905559 : Int) * (920384507697390441395089 : Int) = (19640594554141029102481 : Int) * 959366722217 * 959366722217 := rfl
  have hBridge8 : (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) = N3.frac (19640594554141029102481) (920384507697390441395089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F04LogY ^ 2) = (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) := pow_two q11EdgeS000G027082F04LogY
  have hBridge10 : (q11EdgeS000G027082F04LogY ^ 2) = N3.frac (19640594554141029102481) (920384507697390441395089) := hBridge9.trans hBridge8
  have hInt11 : (660459967979022766574283264545980943553239811902207321728573380521655466138268565006213701786663793258478316245165034449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (607877122482207123947924815536646840507351768238782902429686775663097129702803950953989467842786504841938404591950542734832928622154310304420961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2922625386949013329638109990483001454025854795478817195747584921629933820657488687126367050396823895063394536401 : Int) * (19640594554141029102481 : Int) * (607877122482207123947924815536646840507351768238782902429686775663097129702803950953989467842786504841938404591950542734832928622154310304420961 : Int) = (57402100258705109112973274550720798236005262218024325123136775776181146192706683298041487446685745496426809585204640418219832113910881 : Int) * 660459967979022766574283264545980943553239811902207321728573380521655466138268565006213701786663793258478316245165034449 * 920384507697390441395089 := rfl
  have hBridge15 : (q11EdgeS000G027082F04LogP5 * (q11EdgeS000G027082F04LogY ^ 2)) = N3.frac (57402100258705109112973274550720798236005262218024325123136775776181146192706683298041487446685745496426809585204640418219832113910881) (607877122482207123947924815536646840507351768238782902429686775663097129702803950953989467842786504841938404591950542734832928622154310304420961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (607877122482207123947924815536646840507351768238782902429686775663097129702803950953989467842786504841938404591950542734832928622154310304420961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (607877122482207123947924815536646840507351768238782902429686775663097129702803950953989467842786504841938404591950542734832928622154310304420961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57402100258705109112973274550720798236005262218024325123136775776181146192706683298041487446685745496426809585204640418219832113910881 : Int) * 607877122482207123947924815536646840507351768238782902429686775663097129702803950953989467842786504841938404591950542734832928622154310304420961 = (57402100258705109112973274550720798236005262218024325123136775776181146192706683298041487446685745496426809585204640418219832113910881 : Int) * 607877122482207123947924815536646840507351768238782902429686775663097129702803950953989467842786504841938404591950542734832928622154310304420961 := rfl
  have hBridge19 : (q11EdgeS000G027082F04LogP5 * (q11EdgeS000G027082F04LogY ^ 2)) = q11EdgeS000G027082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F04LogY ^ 2) 5 q11EdgeS000G027082F04LogP5 q11EdgeS000G027082F04LogP6 q11EdgeS000G027082F04LogP5_exact hBridge19
def q11EdgeS000G027082F04LogPositive : QI := ⟨((4249190870427 : Rat) / 1099511627776), ((4249190870491 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G027082F04LogPositive_exact : logPos q11EdgeS000G027082F04LogArgument q11EdgeS000G027082F04LogK = q11EdgeS000G027082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G027082F04LogArgument q11EdgeS000G027082F04LogK q11EdgeS000G027082F04LogDown q11EdgeS000G027082F04LogUp q11EdgeS000G027082F04LogY q11EdgeS000G027082F04LogH0 q11EdgeS000G027082F04LogP6 q11EdgeS000G027082F04LogPositive
    q11EdgeS000G027082F04LogDown_exact q11EdgeS000G027082F04LogUp_exact q11EdgeS000G027082F04LogY_exact q11EdgeS000G027082F04LogH0_exact q11EdgeS000G027082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F04LogDown = N3.frac (409610908329) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G027082F04LogUp = N3.frac (819221816659) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G027082F04LogY = N3.frac (-140144905559) (959366722217) := rfl
  have hBridge7 : q11EdgeS000G027082F04LogH0 = N3.frac (2304983923548906706415428648678884661291806012084683264782779720141349081273403265525686666821911600171175591026806463358252) (2288493789047313886179891511651823969411975948241148369789506763507536190169100577746530476690790043640627365789496844365785) := rfl
  have hBridge8 : q11EdgeS000G027082F04LogP6 = N3.frac (57402100258705109112973274550720798236005262218024325123136775776181146192706683298041487446685745496426809585204640418219832113910881) (607877122482207123947924815536646840507351768238782902429686775663097129702803950953989467842786504841938404591950542734832928622154310304420961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409610908329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409610908328 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G027082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (959366722217 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959366722216 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140144905559 : Int) * 1 < (0 : Int) * 959366722217 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140144905558 rfl
  have hBridge16 : q11EdgeS000G027082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G027082F04LogY) = N3.frac (140144905559) (959366722217) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140144905559) (959366722217))
  have hInt18 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2288493789047313886179891511651823969411975948241148369789506763507536190169100577746530476690790043640627365789496844365785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2195504785212284178112750735150071624884241434369350957808932129947377184740034000227689915666937765199647061410980667984868139634145345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140144905559 : Int) * (2304983923548906706415428648678884661291806012084683264782779720141349081273403265525686666821911600171175591026806463358252 : Int) * (2195504785212284178112750735150071624884241434369350957808932129947377184740034000227689915666937765199647061410980667984868139634145345 : Int) = (-323031754280774806488291987389605280974193856504156348853410454528709817125912516105619558410382299877835971438457799644713020523322868 : Int) * 959366722217 * 2288493789047313886179891511651823969411975948241148369789506763507536190169100577746530476690790043640627365789496844365785 := rfl
  have hBridge22 : (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogH0) = N3.frac (-323031754280774806488291987389605280974193856504156348853410454528709817125912516105619558410382299877835971438457799644713020523322868) (2195504785212284178112750735150071624884241434369350957808932129947377184740034000227689915666937765199647061410980667984868139634145345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2195504785212284178112750735150071624884241434369350957808932129947377184740034000227689915666937765199647061410980667984868139634145345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2195504785212284178112750735150071624884241434369350957808932129947377184740034000227689915666937765199647061410980667984868139634145345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-323031754280774806488291987389605280974193856504156348853410454528709817125912516105619558410382299877835971438457799644713020523322868 : Int) * (2195504785212284178112750735150071624884241434369350957808932129947377184740034000227689915666937765199647061410980667984868139634145345 : Int) = (-646063508561549612976583974779210561948387713008312697706820909057419634251825032211239116820764599755671942876915599289426041046645736 : Int) * 1 * 2195504785212284178112750735150071624884241434369350957808932129947377184740034000227689915666937765199647061410980667984868139634145345 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogH0)) = N3.frac (-646063508561549612976583974779210561948387713008312697706820909057419634251825032211239116820764599755671942876915599289426041046645736) (2195504785212284178112750735150071624884241434369350957808932129947377184740034000227689915666937765199647061410980667984868139634145345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (607877122482207123947924815536646840507351768238782902429686775663097129702803950953989467842786504841938404591950542734832928622154310304420961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (583177082506456887405607274880547235220647247186240200081430327281896900009479937780886105943874215017932246889989973566090849723354902765930644798719190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140144905559 : Int) * (57402100258705109112973274550720798236005262218024325123136775776181146192706683298041487446685745496426809585204640418219832113910881 : Int) * (583177082506456887405607274880547235220647247186240200081430327281896900009479937780886105943874215017932246889989973566090849723354902765930644798719190537 : Int) = (8044611919644476984268429823601744424162051266972049911946714486992665654853250545392146907879657850148244801274180295099972634504875747887487479 : Int) * 959366722217 * 607877122482207123947924815536646840507351768238782902429686775663097129702803950953989467842786504841938404591950542734832928622154310304420961 := rfl
  have hBridge32 : ((-q11EdgeS000G027082F04LogY) * q11EdgeS000G027082F04LogP6) = N3.frac (8044611919644476984268429823601744424162051266972049911946714486992665654853250545392146907879657850148244801274180295099972634504875747887487479) (583177082506456887405607274880547235220647247186240200081430327281896900009479937780886105943874215017932246889989973566090849723354902765930644798719190537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (959366722217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140144905559 : Int) * (-140144905559 : Int) * (920384507697390441395089 : Int) = (19640594554141029102481 : Int) * 959366722217 * 959366722217 := rfl
  have hBridge37 : (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) = N3.frac (19640594554141029102481) (920384507697390441395089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G027082F04LogY ^ 2) = (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogY) := pow_two q11EdgeS000G027082F04LogY
  have hBridge39 : (q11EdgeS000G027082F04LogY ^ 2) = N3.frac (19640594554141029102481) (920384507697390441395089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 920384507697390441395089 - (19640594554141029102481 : Int) * 1) * (920384507697390441395089 : Int) = (900743913143249412292608 : Int) * 1 * 920384507697390441395089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G027082F04LogY ^ 2)) = N3.frac (900743913143249412292608) (920384507697390441395089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (583177082506456887405607274880547235220647247186240200081430327281896900009479937780886105943874215017932246889989973566090849723354902765930644798719190537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (920384507697390441395089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (570732343883648529993805575831357292620643884780353876063691101366793186290068542122366433550797645780562087695005153766878254332073386338781095929539723264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (900743913143249412292608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8044611919644476984268429823601744424162051266972049911946714486992665654853250545392146907879657850148244801274180295099972634504875747887487479 : Int) * 920384507697390441395089 * (570732343883648529993805575831357292620643884780353876063691101366793186290068542122366433550797645780562087695005153766878254332073386338781095929539723264 : Int) = (8044611919644476984268429823601744424162051266972049911946714486992665654853250545392146907879657850148244801274180295099972634504875747887487479 : Int) * 583177082506456887405607274880547235220647247186240200081430327281896900009479937780886105943874215017932246889989973566090849723354902765930644798719190537 * (900743913143249412292608 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G027082F04LogY) * q11EdgeS000G027082F04LogP6) / ((1 : Rat) - (q11EdgeS000G027082F04LogY ^ 2))) = N3.frac (8044611919644476984268429823601744424162051266972049911946714486992665654853250545392146907879657850148244801274180295099972634504875747887487479) (570732343883648529993805575831357292620643884780353876063691101366793186290068542122366433550797645780562087695005153766878254332073386338781095929539723264) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (570732343883648529993805575831357292620643884780353876063691101366793186290068542122366433550797645780562087695005153766878254332073386338781095929539723264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (285366171941824264996902787915678646310321942390176938031845550683396593145034271061183216775398822890281043847502576883439127166036693169390547964769861632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8044611919644476984268429823601744424162051266972049911946714486992665654853250545392146907879657850148244801274180295099972634504875747887487479 : Int) * (285366171941824264996902787915678646310321942390176938031845550683396593145034271061183216775398822890281043847502576883439127166036693169390547964769861632 : Int) = (8044611919644476984268429823601744424162051266972049911946714486992665654853250545392146907879657850148244801274180295099972634504875747887487479 : Int) * 1 * 570732343883648529993805575831357292620643884780353876063691101366793186290068542122366433550797645780562087695005153766878254332073386338781095929539723264 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G027082F04LogY) * q11EdgeS000G027082F04LogP6) / ((1 : Rat) - (q11EdgeS000G027082F04LogY ^ 2)))) = N3.frac (8044611919644476984268429823601744424162051266972049911946714486992665654853250545392146907879657850148244801274180295099972634504875747887487479) (285366171941824264996902787915678646310321942390176938031845550683396593145034271061183216775398822890281043847502576883439127166036693169390547964769861632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G027082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G027082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G027082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G027082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819221816659 : Int) * 549755813888 - (409610908329 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G027082F04LogUp - q11EdgeS000G027082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819221816658 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409610908329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (819221816658 : Int) = (1 : Int) * 1099511627776 * (409610908329 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G027082F04LogUp - q11EdgeS000G027082F04LogDown) / q11EdgeS000G027082F04LogDown) = N3.frac (1) (819221816658) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2195504785212284178112750735150071624884241434369350957808932129947377184740034000227689915666937765199647061410980667984868139634145345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (285366171941824264996902787915678646310321942390176938031845550683396593145034271061183216775398822890281043847502576883439127166036693169390547964769861632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (47085418370401003724488960006086976641203120494379194775254515862760437868930654725095230767940805776896372234837925185767455982396054372949440414187027169280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-646063508561549612976583974779210561948387713008312697706820909057419634251825032211239116820764599755671942876915599289426041046645736 : Int) * 285366171941824264996902787915678646310321942390176938031845550683396593145034271061183216775398822890281043847502576883439127166036693169390547964769861632 - (8044611919644476984268429823601744424162051266972049911946714486992665654853250545392146907879657850148244801274180295099972634504875747887487479 : Int) * 2195504785212284178112750735150071624884241434369350957808932129947377184740034000227689915666937765199647061410980667984868139634145345) * (47085418370401003724488960006086976641203120494379194775254515862760437868930654725095230767940805776896372234837925185767455982396054372949440414187027169280 : Int) = (-13855661259441347101058151221371447252558970667408641773504849411689529521339408792731857882706340133539259820783295434163121547968179142876761862041534184499 : Int) * 2195504785212284178112750735150071624884241434369350957808932129947377184740034000227689915666937765199647061410980667984868139634145345 * 285366171941824264996902787915678646310321942390176938031845550683396593145034271061183216775398822890281043847502576883439127166036693169390547964769861632 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082F04LogY) * q11EdgeS000G027082F04LogP6) / ((1 : Rat) - (q11EdgeS000G027082F04LogY ^ 2))))) = N3.frac (-13855661259441347101058151221371447252558970667408641773504849411689529521339408792731857882706340133539259820783295434163121547968179142876761862041534184499) (47085418370401003724488960006086976641203120494379194775254515862760437868930654725095230767940805776896372234837925185767455982396054372949440414187027169280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G027082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (47085418370401003724488960006086976641203120494379194775254515862760437868930654725095230767940805776896372234837925185767455982396054372949440414187027169280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4490415417709446308564086914642999328728019761503142812276317201877635752575936768064044071954804017724644874080460089279885862578969418806976357859328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-13855661259441347101058151221371447252558970667408641773504849411689529521339408792731857882706340133539259820783295434163121547968179142876761862041534184499 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 47085418370401003724488960006086976641203120494379194775254515862760437868930654725095230767940805776896372234837925185767455982396054372949440414187027169280) * (4490415417709446308564086914642999328728019761503142812276317201877635752575936768064044071954804017724644874080460089279885862578969418806976357859328000000000000000000000 : Int) = (17353733889973842149199913202667085427641809466600553766207896487243619497618400323713057141545976243632804457490270565902498892002933627660064105739199355224003331304478781 : Int) * 47085418370401003724488960006086976641203120494379194775254515862760437868930654725095230767940805776896372234837925185767455982396054372949440414187027169280 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082F04LogY) * q11EdgeS000G027082F04LogP6) / ((1 : Rat) - (q11EdgeS000G027082F04LogY ^ 2))))) + ((q11EdgeS000G027082F04LogK : Rat) * L2.lo)) = N3.frac (17353733889973842149199913202667085427641809466600553766207896487243619497618400323713057141545976243632804457490270565902498892002933627660064105739199355224003331304478781) (4490415417709446308564086914642999328728019761503142812276317201877635752575936768064044071954804017724644874080460089279885862578969418806976357859328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2195504785212284178112750735150071624884241434369350957808932129947377184740034000227689915666937765199647061410980667984868139634145345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (285366171941824264996902787915678646310321942390176938031845550683396593145034271061183216775398822890281043847502576883439127166036693169390547964769861632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (47085418370401003724488960006086976641203120494379194775254515862760437868930654725095230767940805776896372234837925185767455982396054372949440414187027169280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-646063508561549612976583974779210561948387713008312697706820909057419634251825032211239116820764599755671942876915599289426041046645736 : Int) * 285366171941824264996902787915678646310321942390176938031845550683396593145034271061183216775398822890281043847502576883439127166036693169390547964769861632 + (8044611919644476984268429823601744424162051266972049911946714486992665654853250545392146907879657850148244801274180295099972634504875747887487479 : Int) * 2195504785212284178112750735150071624884241434369350957808932129947377184740034000227689915666937765199647061410980667984868139634145345) * (47085418370401003724488960006086976641203120494379194775254515862760437868930654725095230767940805776896372234837925185767455982396054372949440414187027169280 : Int) = (-13855661256786625167575473816562865410770395007435164855404072940747113740631829126630285202726931653938972730234374649742642050585188173490152865238663316429 : Int) * 2195504785212284178112750735150071624884241434369350957808932129947377184740034000227689915666937765199647061410980667984868139634145345 * 285366171941824264996902787915678646310321942390176938031845550683396593145034271061183216775398822890281043847502576883439127166036693169390547964769861632 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082F04LogY) * q11EdgeS000G027082F04LogP6) / ((1 : Rat) - (q11EdgeS000G027082F04LogY ^ 2))))) = N3.frac (-13855661256786625167575473816562865410770395007435164855404072940747113740631829126630285202726931653938972730234374649742642050585188173490152865238663316429) (47085418370401003724488960006086976641203120494379194775254515862760437868930654725095230767940805776896372234837925185767455982396054372949440414187027169280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (47085418370401003724488960006086976641203120494379194775254515862760437868930654725095230767940805776896372234837925185767455982396054372949440414187027169280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819221816658 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (47085418370401003724488960006086976641203120494379194775254515862760437868930654725095230767940805776896372234837925185767455982396054372949440414187027169280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13855661256786625167575473816562865410770395007435164855404072940747113740631829126630285202726931653938972730234374649742642050585188173490152865238663316429 : Int) * 819221816658 + (1 : Int) * 47085418370401003724488960006086976641203120494379194775254515862760437868930654725095230767940805776896372234837925185767455982396054372949440414187027169280) * (47085418370401003724488960006086976641203120494379194775254515862760437868930654725095230767940805776896372234837925185767455982396054372949440414187027169280 : Int) = (-13855661256729149380904551058696488247140257009532320532378491270660801272427287520782300463417790413610326661022947230073292469880985550205727626919817528269 : Int) * 47085418370401003724488960006086976641203120494379194775254515862760437868930654725095230767940805776896372234837925185767455982396054372949440414187027169280 * 819221816658 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082F04LogY) * q11EdgeS000G027082F04LogP6) / ((1 : Rat) - (q11EdgeS000G027082F04LogY ^ 2))))) + ((q11EdgeS000G027082F04LogUp - q11EdgeS000G027082F04LogDown) / q11EdgeS000G027082F04LogDown)) = N3.frac (-13855661256729149380904551058696488247140257009532320532378491270660801272427287520782300463417790413610326661022947230073292469880985550205727626919817528269) (47085418370401003724488960006086976641203120494379194775254515862760437868930654725095230767940805776896372234837925185767455982396054372949440414187027169280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G027082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (47085418370401003724488960006086976641203120494379194775254515862760437868930654725095230767940805776896372234837925185767455982396054372949440414187027169280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4490415417709446308564086914642999328728019761503142812276317201877635752575936768064044071954804017724644874080460089279885862578969418806976357859328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13855661256729149380904551058696488247140257009532320532378491270660801272427287520782300463417790413610326661022947230073292469880985550205727626919817528269 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 47085418370401003724488960006086976641203120494379194775254515862760437868930654725095230767940805776896372234837925185767455982396054372949440414187027169280) * (4490415417709446308564086914642999328728019761503142812276317201877635752575936768064044071954804017724644874080460089279885862578969418806976357859328000000000000000000000 : Int) = (17353733890232497479899463132562235138083937401811052871754235223205057048884464811849932298568655920478307744268529179369830521898737188278048779336162568426260167478978499 : Int) * 47085418370401003724488960006086976641203120494379194775254515862760437868930654725095230767940805776896372234837925185767455982396054372949440414187027169280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082F04LogY) * q11EdgeS000G027082F04LogP6) / ((1 : Rat) - (q11EdgeS000G027082F04LogY ^ 2))))) + ((q11EdgeS000G027082F04LogUp - q11EdgeS000G027082F04LogDown) / q11EdgeS000G027082F04LogDown)) + ((q11EdgeS000G027082F04LogK : Rat) * L2.hi)) = N3.frac (17353733890232497479899463132562235138083937401811052871754235223205057048884464811849932298568655920478307744268529179369830521898737188278048779336162568426260167478978499) (4490415417709446308564086914642999328728019761503142812276317201877635752575936768064044071954804017724644874080460089279885862578969418806976357859328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4490415417709446308564086914642999328728019761503142812276317201877635752575936768064044071954804017724644874080460089279885862578969418806976357859328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249190870427 : Int) * 4490415417709446308564086914642999328728019761503142812276317201877635752575936768064044071954804017724644874080460089279885862578969418806976357859328000000000000000000000 ≤ (17353733889973842149199913202667085427641809466600553766207896487243619497618400323713057141545976243632804457490270565902498892002933627660064105739199355224003331304478781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1052717060020320158033313564303994570424824273758657229760351063378732309980144255194873300150296183621967598284899217039210190775608937528680052020495909834081976562221056 rfl
  have hInt115 : (17353733889973842149199913202667085427641809466600553766207896487243619497618400323713057141545976243632804457490270565902498892002933627660064105739199355224003331304478781 : Int) * 1099511627776 < ((4249190870427 : Int)+1) * 4490415417709446308564086914642999328728019761503142812276317201877635752575936768064044071954804017724644874080460089279885862578969418806976357859328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3437698357689126150530773350339004758303195487744485582515966138498903442595792512869170771804507834102677275795560872240675671803360481278296305838832090165918023437778943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082F04LogY) * q11EdgeS000G027082F04LogP6) / ((1 : Rat) - (q11EdgeS000G027082F04LogY ^ 2))))) + ((q11EdgeS000G027082F04LogK : Rat) * L2.lo))) = N3.frac (4249190870427) 1099511627776 := root129_rdn_cert (4249190870427 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4490415417709446308564086914642999328728019761503142812276317201877635752575936768064044071954804017724644874080460089279885862578969418806976357859328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249190870491 : Int)-1) * 4490415417709446308564086914642999328728019761503142812276317201877635752575936768064044071954804017724644874080460089279885862578969418806976357859328000000000000000000000 < (17353733890232497479899463132562235138083937401811052871754235223205057048884464811849932298568655920478307744268529179369830521898737188278048779336162568426260167478978499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2551089434726930928098581077234187549097316043707593430394837702609694918459973255262226004830618778490607391374509378352559054917552519906241025287579368882027697195188223 rfl
  have hInt119 : (17353733890232497479899463132562235138083937401811052871754235223205057048884464811849932298568655920478307744268529179369830521898737188278048779336162568426260167478978499 : Int) * 1099511627776 ≤ (4249190870491 : Int) * 4490415417709446308564086914642999328728019761503142812276317201877635752575936768064044071954804017724644874080460089279885862578969418806976357859328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1939325982982515380465505837408811779630703717795549381881479499267940834115963512801818067124185239234037482705950710927326807661416898900735332571748631117972302804811776 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082F04LogY) * q11EdgeS000G027082F04LogP6) / ((1 : Rat) - (q11EdgeS000G027082F04LogY ^ 2))))) + ((q11EdgeS000G027082F04LogUp - q11EdgeS000G027082F04LogDown) / q11EdgeS000G027082F04LogDown)) + ((q11EdgeS000G027082F04LogK : Rat) * L2.hi))) = N3.frac (4249190870491) 1099511627776 := root129_rup_cert (4249190870491 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G027082F04LogPositive.lo = N3.frac (4249190870427) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G027082F04LogPositive.hi = N3.frac (4249190870491) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249190870427 : Int) * 1099511627776 = (4249190870427 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082F04LogY) * q11EdgeS000G027082F04LogP6) / ((1 : Rat) - (q11EdgeS000G027082F04LogY ^ 2))))) + ((q11EdgeS000G027082F04LogK : Rat) * L2.lo))) = q11EdgeS000G027082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249190870491 : Int) * 1099511627776 = (4249190870491 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G027082F04LogY * q11EdgeS000G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082F04LogY) * q11EdgeS000G027082F04LogP6) / ((1 : Rat) - (q11EdgeS000G027082F04LogY ^ 2))))) + ((q11EdgeS000G027082F04LogUp - q11EdgeS000G027082F04LogDown) / q11EdgeS000G027082F04LogDown)) + ((q11EdgeS000G027082F04LogK : Rat) * L2.hi))) = q11EdgeS000G027082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G027082F04LogValue : QI := ⟨((4249190870427 : Rat) / 1099511627776), ((4249190870491 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G027082F04LogValue_exact : logI q11EdgeS000G027082F04LogArgument = q11EdgeS000G027082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G027082F04LogArgument q11EdgeS000G027082F04LogK q11EdgeS000G027082F04LogPositive q11EdgeS000G027082F04LogValue q11EdgeS000G027082F04LogK_exact q11EdgeS000G027082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F04LogArgument = N3.frac (4660882438411989631222170688666634134203961) (97743186211170453044118890673624025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97743186211170453044118890673624025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97743186211170453044118890673624024999999 rfl
  have hInt7 : (0 : Int) * 97743186211170453044118890673624025000000 < (4660882438411989631222170688666634134203961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4660882438411989631222170688666634134203960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G027082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082F04LogPositive.lo = N3.frac (4249190870427) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G027082F04LogPositive.hi = N3.frac (4249190870491) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G027082F04LogValue.lo = N3.frac (4249190870427) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G027082F04LogValue.hi = N3.frac (4249190870491) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4249190870427 : Int) * 1099511627776 = (4249190870427 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G027082F04LogPositive.lo = q11EdgeS000G027082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4249190870491 : Int) * 1099511627776 = (4249190870491 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G027082F04LogPositive.hi = q11EdgeS000G027082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G027082F04AtanMagnitude : Rat := ((2158854913612529968469 : Rat) / 15096369862500000000)
def q11EdgeS000G027082F04AtanReduced : Rat := ((15096369862500000000 : Rat) / 2158854913612529968469)
def q11EdgeS000G027082F04AtanRatio : Rat := ((15096369862500000000 : Rat) / 2158854913612529968469)
def q11EdgeS000G027082F04AtanDown : Rat := ((7688628863 : Rat) / 1099511627776)
def q11EdgeS000G027082F04AtanUp : Rat := ((60067413 : Rat) / 8589934592)
def q11EdgeS000G027082F04AtanIndex : Nat := 0
theorem q11EdgeS000G027082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G027082F04AtanArgument = q11EdgeS000G027082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G027082F04AtanArgument = N3.frac (2158854913612529968469) (15096369862500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt5 : (0 : Int) * 15096369862500000000 ≤ (2158854913612529968469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2158854913612529968469 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G027082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G027082F04AtanMagnitude = N3.frac (2158854913612529968469) (15096369862500000000) := rfl
  have hInt8 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2158854913612529968469 : Int) * 15096369862500000000 = (2158854913612529968469 : Int) * 15096369862500000000 := rfl
  have hBridge11 : q11EdgeS000G027082F04AtanArgument = q11EdgeS000G027082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G027082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G027082F04AtanMagnitude = q11EdgeS000G027082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G027082F04AtanMagnitude = N3.frac (2158854913612529968469) (15096369862500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt5 : (1 : Int) * 15096369862500000000 < (2158854913612529968469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2143758543750029968468 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G027082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2158854913612529968469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2158854913612529968469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15096369862500000000 * (2158854913612529968469 : Int) = (15096369862500000000 : Int) * 1 * (2158854913612529968469 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G027082F04AtanMagnitude) = N3.frac (15096369862500000000) (2158854913612529968469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G027082F04AtanReduced = N3.frac (15096369862500000000) (2158854913612529968469) := rfl
  have hInt14 : (2158854913612529968469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2158854913612529968469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15096369862500000000 : Int) * 2158854913612529968469 = (15096369862500000000 : Int) * 2158854913612529968469 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G027082F04AtanMagnitude) = q11EdgeS000G027082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G027082F04AtanIndex_exact : atIdx q11EdgeS000G027082F04AtanReduced = q11EdgeS000G027082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G027082F04AtanReduced = N3.frac (15096369862500000000) (2158854913612529968469) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2158854913612529968469 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2158854913612529968468 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (15096369862500000000 : Int) * 8 < (1 : Int) * 2158854913612529968469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2038083954712529968468 rfl
  have hBridge13 : q11EdgeS000G027082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G027082F04AtanIndex]
theorem q11EdgeS000G027082F04AtanRatio_exact : (q11EdgeS000G027082F04AtanReduced - (q11EdgeS000G027082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G027082F04AtanReduced * ((q11EdgeS000G027082F04AtanIndex : Rat) / 4)) = q11EdgeS000G027082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G027082F04AtanReduced = N3.frac (15096369862500000000) (2158854913612529968469) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G027082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G027082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G027082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G027082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2158854913612529968469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2158854913612529968469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15096369862500000000 : Int) * 1 - (0 : Int) * 2158854913612529968469) * (2158854913612529968469 : Int) = (15096369862500000000 : Int) * 2158854913612529968469 * 1 := rfl
  have hBridge16 : (q11EdgeS000G027082F04AtanReduced - ((q11EdgeS000G027082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (15096369862500000000) (2158854913612529968469) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2158854913612529968469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15096369862500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2158854913612529968469 * 1 := rfl
  have hBridge22 : (q11EdgeS000G027082F04AtanReduced * ((q11EdgeS000G027082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G027082F04AtanReduced * ((q11EdgeS000G027082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2158854913612529968469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2158854913612529968469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (15096369862500000000 : Int) * 1 * (2158854913612529968469 : Int) = (15096369862500000000 : Int) * 2158854913612529968469 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082F04AtanReduced - ((q11EdgeS000G027082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082F04AtanReduced * ((q11EdgeS000G027082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (15096369862500000000) (2158854913612529968469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G027082F04AtanRatio = N3.frac (15096369862500000000) (2158854913612529968469) := rfl
  have hInt35 : (2158854913612529968469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2158854913612529968469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (15096369862500000000 : Int) * 2158854913612529968469 = (15096369862500000000 : Int) * 2158854913612529968469 := rfl
  have hBridge38 : ((q11EdgeS000G027082F04AtanReduced - ((q11EdgeS000G027082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082F04AtanReduced * ((q11EdgeS000G027082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G027082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G027082F04AtanDown_exact : rdn q11EdgeS000G027082F04AtanRatio = q11EdgeS000G027082F04AtanDown := by
  have hBridge1 : q11EdgeS000G027082F04AtanRatio = N3.frac (15096369862500000000) (2158854913612529968469) := rfl
  have hInt2 : 0 < (2158854913612529968469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (7688628863 : Int) * 2158854913612529968469 ≤ (15096369862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1195254786776766679253 rfl
  have hInt4 : (15096369862500000000 : Int) * 1099511627776 < ((7688628863 : Int)+1) * 2158854913612529968469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 963600126835763289215 rfl
  have hBridge5 : (rdn q11EdgeS000G027082F04AtanRatio) = N3.frac (7688628863) 1099511627776 := root129_rdn_cert (7688628863 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082F04AtanDown = N3.frac (7688628863) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7688628863 : Int) * 1099511627776 = (7688628863 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G027082F04AtanRatio) = q11EdgeS000G027082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G027082F04AtanUp_exact : rup q11EdgeS000G027082F04AtanRatio = q11EdgeS000G027082F04AtanUp := by
  have hBridge1 : q11EdgeS000G027082F04AtanRatio = N3.frac (15096369862500000000) (2158854913612529968469) := rfl
  have hInt2 : 0 < (2158854913612529968469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((7688628864 : Int)-1) * 2158854913612529968469 < (15096369862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1195254786776766679252 rfl
  have hInt4 : (15096369862500000000 : Int) * 1099511627776 ≤ (7688628864 : Int) * 2158854913612529968469 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 963600126835763289216 rfl
  have hBridge5 : (rup q11EdgeS000G027082F04AtanRatio) = N3.frac (7688628864) 1099511627776 := root129_rup_cert (7688628864 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082F04AtanUp = N3.frac (60067413) (8589934592) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7688628864 : Int) * 8589934592 = (60067413 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G027082F04AtanRatio) = q11EdgeS000G027082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G027082F04AtanH0 : Rat := ((8947349991266776938056487634338678151130376235773242555982010416129431566608060985366186130169723970425090621682762450678213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G027082F04AtanH1 : Rat := ((2466992647114986172301264141015076168593767459743223565826951168221727903759660181715831855067604283 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G027082F04AtanH2 : Rat := ((1224382251156585027079091493381615515453686108166831055816596385574877955013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G027082F04AtanH3 : Rat := ((144683159459597643934303301731262107430032968034879 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G027082F04AtanH4 : Rat := ((13297651980636784311713015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G027082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082F04AtanP1 : Rat := ((59115013792956672769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G027082F04AtanP2 : Rat := ((3494584855741457667132646882882946127361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G027082F04AtanP3 : Rat := ((206582431947813774549178211429603238624285350337452274532609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G027082F04AtanP4 : Rat := ((12212123313977544493920517618121191534565321570208105879890416940625787232824321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G027082F04AtanP5 : Rat := ((721919838147070294962557413041832871948943914230719240797864709452083803970420231492866122861614849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G027082F04AtanP6 : Rat := ((42676301189473109261661279163879267449876996376026051590898342064365677835730121830301048719529829543531312689404346881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G027082F04AtanH6_exact : hsum (-q11EdgeS000G027082F04AtanDown ^ 2) 6 0 = q11EdgeS000G027082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G027082F04AtanDown = N3.frac (7688628863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7688628863 : Int) * (7688628863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59115013792956672769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F04AtanDown ^ 2) = (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) := pow_two q11EdgeS000G027082F04AtanDown
  have hBridge8 : (q11EdgeS000G027082F04AtanDown ^ 2) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F04AtanDown ^ 2)) = N3.frac (-59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G027082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G027082F04AtanH5_exact : hsum (-q11EdgeS000G027082F04AtanDown ^ 2) 5 1 = q11EdgeS000G027082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G027082F04AtanDown = N3.frac (7688628863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7688628863 : Int) * (7688628863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59115013792956672769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F04AtanDown ^ 2) = (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) := pow_two q11EdgeS000G027082F04AtanDown
  have hBridge8 : (q11EdgeS000G027082F04AtanDown ^ 2) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F04AtanDown ^ 2)) = N3.frac (-59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-59115013792956672769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F04AtanDown ^ 2)) * q11EdgeS000G027082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082F04AtanDown ^ 2)) * q11EdgeS000G027082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082F04AtanDown ^ 2)) * q11EdgeS000G027082F04AtanH6)) = q11EdgeS000G027082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F04AtanDown ^ 2) 5 0 q11EdgeS000G027082F04AtanH6 q11EdgeS000G027082F04AtanH5 q11EdgeS000G027082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dbc51b6b7b2ce423 : q11EdgeS000G027082F04AtanH4 = N3.frac (13297651980636784311713015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G027082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F04AtanH4_exact : hsum (-q11EdgeS000G027082F04AtanDown ^ 2) 4 2 = q11EdgeS000G027082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G027082F04AtanDown = N3.frac (7688628863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7688628863 : Int) * (7688628863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59115013792956672769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F04AtanDown ^ 2) = (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) := pow_two q11EdgeS000G027082F04AtanDown
  have hBridge8 : (q11EdgeS000G027082F04AtanDown ^ 2) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F04AtanDown ^ 2)) = N3.frac (-59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F04AtanH4 = N3.frac (13297651980636784311713015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dbc51b6b7b2ce423
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-59115013792956672769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-59115013792956672769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F04AtanDown ^ 2)) * q11EdgeS000G027082F04AtanH5) = N3.frac (-59115013792956672769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-59115013792956672769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297651980636784311713015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082F04AtanDown ^ 2)) * q11EdgeS000G027082F04AtanH5)) = N3.frac (13297651980636784311713015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297651980636784311713015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297651980636784311713015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082F04AtanDown ^ 2)) * q11EdgeS000G027082F04AtanH5)) = q11EdgeS000G027082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F04AtanDown ^ 2) 4 1 q11EdgeS000G027082F04AtanH5 q11EdgeS000G027082F04AtanH4 q11EdgeS000G027082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_58a72b0e9528ebe5 : q11EdgeS000G027082F04AtanH3 = N3.frac (144683159459597643934303301731262107430032968034879) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G027082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F04AtanH3_exact : hsum (-q11EdgeS000G027082F04AtanDown ^ 2) 3 3 = q11EdgeS000G027082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G027082F04AtanDown = N3.frac (7688628863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7688628863 : Int) * (7688628863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59115013792956672769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F04AtanDown ^ 2) = (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) := pow_two q11EdgeS000G027082F04AtanDown
  have hBridge8 : (q11EdgeS000G027082F04AtanDown ^ 2) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F04AtanDown ^ 2)) = N3.frac (-59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F04AtanH3 = N3.frac (144683159459597643934303301731262107430032968034879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58a72b0e9528ebe5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F04AtanH4 = N3.frac (13297651980636784311713015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dbc51b6b7b2ce423
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-59115013792956672769 : Int) * (13297651980636784311713015 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-786090880249281123070958235701645129193388535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F04AtanDown ^ 2)) * q11EdgeS000G027082F04AtanH4) = N3.frac (-786090880249281123070958235701645129193388535) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-786090880249281123070958235701645129193388535 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144683159459597643934303301731262107430032968034879 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082F04AtanDown ^ 2)) * q11EdgeS000G027082F04AtanH4)) = N3.frac (144683159459597643934303301731262107430032968034879) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144683159459597643934303301731262107430032968034879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144683159459597643934303301731262107430032968034879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082F04AtanDown ^ 2)) * q11EdgeS000G027082F04AtanH4)) = q11EdgeS000G027082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F04AtanDown ^ 2) 3 2 q11EdgeS000G027082F04AtanH4 q11EdgeS000G027082F04AtanH3 q11EdgeS000G027082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9eeb2d542456baf2 : q11EdgeS000G027082F04AtanH2 = N3.frac (1224382251156585027079091493381615515453686108166831055816596385574877955013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G027082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F04AtanH2_exact : hsum (-q11EdgeS000G027082F04AtanDown ^ 2) 2 4 = q11EdgeS000G027082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G027082F04AtanDown = N3.frac (7688628863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7688628863 : Int) * (7688628863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59115013792956672769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F04AtanDown ^ 2) = (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) := pow_two q11EdgeS000G027082F04AtanDown
  have hBridge8 : (q11EdgeS000G027082F04AtanDown ^ 2) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F04AtanDown ^ 2)) = N3.frac (-59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F04AtanH2 = N3.frac (1224382251156585027079091493381615515453686108166831055816596385574877955013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9eeb2d542456baf2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F04AtanH3 = N3.frac (144683159459597643934303301731262107430032968034879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58a72b0e9528ebe5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-59115013792956672769 : Int) * (144683159459597643934303301731262107430032968034879 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-8552946967062664426734926645403202952046473594576432335342384181509951 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F04AtanDown ^ 2)) * q11EdgeS000G027082F04AtanH3) = N3.frac (-8552946967062664426734926645403202952046473594576432335342384181509951) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-8552946967062664426734926645403202952046473594576432335342384181509951 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224382251156585027079091493381615515453686108166831055816596385574877955013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082F04AtanDown ^ 2)) * q11EdgeS000G027082F04AtanH3)) = N3.frac (1224382251156585027079091493381615515453686108166831055816596385574877955013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224382251156585027079091493381615515453686108166831055816596385574877955013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224382251156585027079091493381615515453686108166831055816596385574877955013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082F04AtanDown ^ 2)) * q11EdgeS000G027082F04AtanH3)) = q11EdgeS000G027082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F04AtanDown ^ 2) 2 3 q11EdgeS000G027082F04AtanH3 q11EdgeS000G027082F04AtanH2 q11EdgeS000G027082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1559c6ce6e76af6d : q11EdgeS000G027082F04AtanH1 = N3.frac (2466992647114986172301264141015076168593767459743223565826951168221727903759660181715831855067604283) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G027082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F04AtanH1_exact : hsum (-q11EdgeS000G027082F04AtanDown ^ 2) 1 5 = q11EdgeS000G027082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G027082F04AtanDown = N3.frac (7688628863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7688628863 : Int) * (7688628863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59115013792956672769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F04AtanDown ^ 2) = (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) := pow_two q11EdgeS000G027082F04AtanDown
  have hBridge8 : (q11EdgeS000G027082F04AtanDown ^ 2) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F04AtanDown ^ 2)) = N3.frac (-59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F04AtanH1 = N3.frac (2466992647114986172301264141015076168593767459743223565826951168221727903759660181715831855067604283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1559c6ce6e76af6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F04AtanH2 = N3.frac (1224382251156585027079091493381615515453686108166831055816596385574877955013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9eeb2d542456baf2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-59115013792956672769 : Int) * (1224382251156585027079091493381615515453686108166831055816596385574877955013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-72379373664972864985929610756523772356263578710383461881888812935879516979653560689355344140997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F04AtanDown ^ 2)) * q11EdgeS000G027082F04AtanH2) = N3.frac (-72379373664972864985929610756523772356263578710383461881888812935879516979653560689355344140997) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-72379373664972864985929610756523772356263578710383461881888812935879516979653560689355344140997 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466992647114986172301264141015076168593767459743223565826951168221727903759660181715831855067604283 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082F04AtanDown ^ 2)) * q11EdgeS000G027082F04AtanH2)) = N3.frac (2466992647114986172301264141015076168593767459743223565826951168221727903759660181715831855067604283) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466992647114986172301264141015076168593767459743223565826951168221727903759660181715831855067604283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466992647114986172301264141015076168593767459743223565826951168221727903759660181715831855067604283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082F04AtanDown ^ 2)) * q11EdgeS000G027082F04AtanH2)) = q11EdgeS000G027082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F04AtanDown ^ 2) 1 4 q11EdgeS000G027082F04AtanH2 q11EdgeS000G027082F04AtanH1 q11EdgeS000G027082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9a3de566b74552f0 : q11EdgeS000G027082F04AtanH0 = N3.frac (8947349991266776938056487634338678151130376235773242555982010416129431566608060985366186130169723970425090621682762450678213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G027082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F04AtanH0_exact : hsum (-q11EdgeS000G027082F04AtanDown ^ 2) 0 6 = q11EdgeS000G027082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G027082F04AtanDown = N3.frac (7688628863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7688628863 : Int) * (7688628863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59115013792956672769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F04AtanDown ^ 2) = (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) := pow_two q11EdgeS000G027082F04AtanDown
  have hBridge8 : (q11EdgeS000G027082F04AtanDown ^ 2) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F04AtanDown ^ 2)) = N3.frac (-59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F04AtanH0 = N3.frac (8947349991266776938056487634338678151130376235773242555982010416129431566608060985366186130169723970425090621682762450678213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9a3de566b74552f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F04AtanH1 = N3.frac (2466992647114986172301264141015076168593767459743223565826951168221727903759660181715831855067604283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1559c6ce6e76af6d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-59115013792956672769 : Int) * (2466992647114986172301264141015076168593767459743223565826951168221727903759660181715831855067604283 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-145836304361325101272296651757993422054336380016915976224254283912443680293754025535018945953615500313869202807613869627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F04AtanDown ^ 2)) * q11EdgeS000G027082F04AtanH1) = N3.frac (-145836304361325101272296651757993422054336380016915976224254283912443680293754025535018945953615500313869202807613869627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-145836304361325101272296651757993422054336380016915976224254283912443680293754025535018945953615500313869202807613869627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947349991266776938056487634338678151130376235773242555982010416129431566608060985366186130169723970425090621682762450678213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082F04AtanDown ^ 2)) * q11EdgeS000G027082F04AtanH1)) = N3.frac (8947349991266776938056487634338678151130376235773242555982010416129431566608060985366186130169723970425090621682762450678213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947349991266776938056487634338678151130376235773242555982010416129431566608060985366186130169723970425090621682762450678213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947349991266776938056487634338678151130376235773242555982010416129431566608060985366186130169723970425090621682762450678213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082F04AtanDown ^ 2)) * q11EdgeS000G027082F04AtanH1)) = q11EdgeS000G027082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F04AtanDown ^ 2) 0 5 q11EdgeS000G027082F04AtanH1 q11EdgeS000G027082F04AtanH0 q11EdgeS000G027082F04AtanH1_exact hBridge33
theorem q11EdgeS000G027082F04AtanP0_exact : (q11EdgeS000G027082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G027082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G027082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8f6e19c6d42f6abb : q11EdgeS000G027082F04AtanP1 = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G027082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F04AtanP1_exact : (q11EdgeS000G027082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G027082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G027082F04AtanP1 = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8f6e19c6d42f6abb
  have hBridge2 : q11EdgeS000G027082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082F04AtanDown = N3.frac (7688628863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7688628863 : Int) * (7688628863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59115013792956672769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F04AtanDown ^ 2) = (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) := pow_two q11EdgeS000G027082F04AtanDown
  have hBridge10 : (q11EdgeS000G027082F04AtanDown ^ 2) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (59115013792956672769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59115013792956672769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F04AtanP0 * (q11EdgeS000G027082F04AtanDown ^ 2)) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59115013792956672769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (59115013792956672769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F04AtanP0 * (q11EdgeS000G027082F04AtanDown ^ 2)) = q11EdgeS000G027082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F04AtanDown ^ 2) 0 q11EdgeS000G027082F04AtanP0 q11EdgeS000G027082F04AtanP1 q11EdgeS000G027082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_862a8cca08cc9aec : q11EdgeS000G027082F04AtanP2 = N3.frac (3494584855741457667132646882882946127361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G027082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F04AtanP2_exact : (q11EdgeS000G027082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G027082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G027082F04AtanP2 = N3.frac (3494584855741457667132646882882946127361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_862a8cca08cc9aec
  have hBridge2 : q11EdgeS000G027082F04AtanP1 = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8f6e19c6d42f6abb
  have hBridge3 : q11EdgeS000G027082F04AtanDown = N3.frac (7688628863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7688628863 : Int) * (7688628863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59115013792956672769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F04AtanDown ^ 2) = (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) := pow_two q11EdgeS000G027082F04AtanDown
  have hBridge10 : (q11EdgeS000G027082F04AtanDown ^ 2) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59115013792956672769 : Int) * (59115013792956672769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3494584855741457667132646882882946127361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F04AtanP1 * (q11EdgeS000G027082F04AtanDown ^ 2)) = N3.frac (3494584855741457667132646882882946127361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3494584855741457667132646882882946127361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3494584855741457667132646882882946127361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F04AtanP1 * (q11EdgeS000G027082F04AtanDown ^ 2)) = q11EdgeS000G027082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F04AtanDown ^ 2) 1 q11EdgeS000G027082F04AtanP1 q11EdgeS000G027082F04AtanP2 q11EdgeS000G027082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0bf37260d503fec0 : q11EdgeS000G027082F04AtanP3 = N3.frac (206582431947813774549178211429603238624285350337452274532609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G027082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F04AtanP3_exact : (q11EdgeS000G027082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G027082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G027082F04AtanP3 = N3.frac (206582431947813774549178211429603238624285350337452274532609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0bf37260d503fec0
  have hBridge2 : q11EdgeS000G027082F04AtanP2 = N3.frac (3494584855741457667132646882882946127361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_862a8cca08cc9aec
  have hBridge3 : q11EdgeS000G027082F04AtanDown = N3.frac (7688628863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7688628863 : Int) * (7688628863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59115013792956672769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F04AtanDown ^ 2) = (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) := pow_two q11EdgeS000G027082F04AtanDown
  have hBridge10 : (q11EdgeS000G027082F04AtanDown ^ 2) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3494584855741457667132646882882946127361 : Int) * (59115013792956672769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (206582431947813774549178211429603238624285350337452274532609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F04AtanP2 * (q11EdgeS000G027082F04AtanDown ^ 2)) = N3.frac (206582431947813774549178211429603238624285350337452274532609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (206582431947813774549178211429603238624285350337452274532609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (206582431947813774549178211429603238624285350337452274532609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F04AtanP2 * (q11EdgeS000G027082F04AtanDown ^ 2)) = q11EdgeS000G027082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F04AtanDown ^ 2) 2 q11EdgeS000G027082F04AtanP2 q11EdgeS000G027082F04AtanP3 q11EdgeS000G027082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4176e4e54cae2004 : q11EdgeS000G027082F04AtanP4 = N3.frac (12212123313977544493920517618121191534565321570208105879890416940625787232824321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G027082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F04AtanP4_exact : (q11EdgeS000G027082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G027082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G027082F04AtanP4 = N3.frac (12212123313977544493920517618121191534565321570208105879890416940625787232824321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4176e4e54cae2004
  have hBridge2 : q11EdgeS000G027082F04AtanP3 = N3.frac (206582431947813774549178211429603238624285350337452274532609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0bf37260d503fec0
  have hBridge3 : q11EdgeS000G027082F04AtanDown = N3.frac (7688628863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7688628863 : Int) * (7688628863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59115013792956672769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F04AtanDown ^ 2) = (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) := pow_two q11EdgeS000G027082F04AtanDown
  have hBridge10 : (q11EdgeS000G027082F04AtanDown ^ 2) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (206582431947813774549178211429603238624285350337452274532609 : Int) * (59115013792956672769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12212123313977544493920517618121191534565321570208105879890416940625787232824321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F04AtanP3 * (q11EdgeS000G027082F04AtanDown ^ 2)) = N3.frac (12212123313977544493920517618121191534565321570208105879890416940625787232824321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12212123313977544493920517618121191534565321570208105879890416940625787232824321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12212123313977544493920517618121191534565321570208105879890416940625787232824321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F04AtanP3 * (q11EdgeS000G027082F04AtanDown ^ 2)) = q11EdgeS000G027082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F04AtanDown ^ 2) 3 q11EdgeS000G027082F04AtanP3 q11EdgeS000G027082F04AtanP4 q11EdgeS000G027082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4bacd0bf05439cc3 : q11EdgeS000G027082F04AtanP5 = N3.frac (721919838147070294962557413041832871948943914230719240797864709452083803970420231492866122861614849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G027082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F04AtanP5_exact : (q11EdgeS000G027082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G027082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G027082F04AtanP5 = N3.frac (721919838147070294962557413041832871948943914230719240797864709452083803970420231492866122861614849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4bacd0bf05439cc3
  have hBridge2 : q11EdgeS000G027082F04AtanP4 = N3.frac (12212123313977544493920517618121191534565321570208105879890416940625787232824321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4176e4e54cae2004
  have hBridge3 : q11EdgeS000G027082F04AtanDown = N3.frac (7688628863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7688628863 : Int) * (7688628863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59115013792956672769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F04AtanDown ^ 2) = (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) := pow_two q11EdgeS000G027082F04AtanDown
  have hBridge10 : (q11EdgeS000G027082F04AtanDown ^ 2) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12212123313977544493920517618121191534565321570208105879890416940625787232824321 : Int) * (59115013792956672769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (721919838147070294962557413041832871948943914230719240797864709452083803970420231492866122861614849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F04AtanP4 * (q11EdgeS000G027082F04AtanDown ^ 2)) = N3.frac (721919838147070294962557413041832871948943914230719240797864709452083803970420231492866122861614849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (721919838147070294962557413041832871948943914230719240797864709452083803970420231492866122861614849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (721919838147070294962557413041832871948943914230719240797864709452083803970420231492866122861614849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F04AtanP4 * (q11EdgeS000G027082F04AtanDown ^ 2)) = q11EdgeS000G027082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F04AtanDown ^ 2) 4 q11EdgeS000G027082F04AtanP4 q11EdgeS000G027082F04AtanP5 q11EdgeS000G027082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d9082627da1e351d : q11EdgeS000G027082F04AtanP6 = N3.frac (42676301189473109261661279163879267449876996376026051590898342064365677835730121830301048719529829543531312689404346881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G027082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F04AtanP6_exact : (q11EdgeS000G027082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G027082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G027082F04AtanP6 = N3.frac (42676301189473109261661279163879267449876996376026051590898342064365677835730121830301048719529829543531312689404346881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d9082627da1e351d
  have hBridge2 : q11EdgeS000G027082F04AtanP5 = N3.frac (721919838147070294962557413041832871948943914230719240797864709452083803970420231492866122861614849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4bacd0bf05439cc3
  have hBridge3 : q11EdgeS000G027082F04AtanDown = N3.frac (7688628863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7688628863 : Int) * (7688628863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (59115013792956672769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F04AtanDown ^ 2) = (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanDown) := pow_two q11EdgeS000G027082F04AtanDown
  have hBridge10 : (q11EdgeS000G027082F04AtanDown ^ 2) = N3.frac (59115013792956672769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (721919838147070294962557413041832871948943914230719240797864709452083803970420231492866122861614849 : Int) * (59115013792956672769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (42676301189473109261661279163879267449876996376026051590898342064365677835730121830301048719529829543531312689404346881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F04AtanP5 * (q11EdgeS000G027082F04AtanDown ^ 2)) = N3.frac (42676301189473109261661279163879267449876996376026051590898342064365677835730121830301048719529829543531312689404346881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42676301189473109261661279163879267449876996376026051590898342064365677835730121830301048719529829543531312689404346881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (42676301189473109261661279163879267449876996376026051590898342064365677835730121830301048719529829543531312689404346881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F04AtanP5 * (q11EdgeS000G027082F04AtanDown ^ 2)) = q11EdgeS000G027082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F04AtanDown ^ 2) 5 q11EdgeS000G027082F04AtanP5 q11EdgeS000G027082F04AtanP6 q11EdgeS000G027082F04AtanP5_exact hBridge19
def q11EdgeS000G027082F04AtanSeries : QI := ⟨((1081150936689155160691509652058715027817703477843634558955540150936031678172631601123443971720357398167344399425516521899598773394377622127647294937595460083977 : Rat) / (45045 * 2 ^ 520)), ((1081150936829774324140493524395186205797583418932801567332579090770057716764626360505417176080534240532712527830317011979495972502507288410185476598177241341687 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G027082F04AtanShifted : QI := ⟨((1081150936689155160691509652058715027817703477843634558955540150936031678172631601123443971720357398167344399425516521899598773394377622127647294937595460083977 : Rat) / (45045 * 2 ^ 520)), ((1081150936829774324140493524395186205797583418932801567332579090770057716764626360505417176080534240532712527830317011979495972502507288410185476598177241341687 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G027082F04AtanPositive : QI := ⟨((4611653278079837149892670860193838011130042762834206326604934946421825491598113076025997137567005854686588742583178158784170324817591345373645915440832218081670788420306155557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4611653278082519247598932416797039485596524529436259404341919070082321517046100227661729887240859640860123514997171775673213712802338331846886645374269563048731897825078593499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G027082F04AtanValue : QI := ⟨((214927540329 : Rat) / 137438953472), ((859710161317 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a6eb1773edd5e24f : q11EdgeS000G027082F04AtanSeries.lo = N3.frac (1081150936689155160691509652058715027817703477843634558955540150936031678172631601123443971720357398167344399425516521899598773394377622127647294937595460083977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6a5a420a245d98c2 : q11EdgeS000G027082F04AtanSeries.hi = N3.frac (1081150936829774324140493524395186205797583418932801567332579090770057716764626360505417176080534240532712527830317011979495972502507288410185476598177241341687) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F04AtanSeries_exact : atser q11EdgeS000G027082F04AtanRatio = q11EdgeS000G027082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G027082F04AtanRatio q11EdgeS000G027082F04AtanDown q11EdgeS000G027082F04AtanUp q11EdgeS000G027082F04AtanH0 q11EdgeS000G027082F04AtanP6 q11EdgeS000G027082F04AtanSeries
    q11EdgeS000G027082F04AtanDown_exact q11EdgeS000G027082F04AtanUp_exact q11EdgeS000G027082F04AtanH0_exact q11EdgeS000G027082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F04AtanDown = N3.frac (7688628863) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G027082F04AtanUp = N3.frac (60067413) (8589934592) := rfl
  have hBridge6 : q11EdgeS000G027082F04AtanH0 = N3.frac (8947349991266776938056487634338678151130376235773242555982010416129431566608060985366186130169723970425090621682762450678213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9a3de566b74552f0
  have hBridge7 : q11EdgeS000G027082F04AtanP6 = N3.frac (42676301189473109261661279163879267449876996376026051590898342064365677835730121830301048719529829543531312689404346881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d9082627da1e351d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (7688628863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7688628863 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G027082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (7688628863 : Int) * (8947349991266776938056487634338678151130376235773242555982010416129431566608060985366186130169723970425090621682762450678213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (68792853390216539098923873949778950750048486802415445839023178594219388286806044700550679304653214807753310133260701007857122397061819 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanH0) = N3.frac (68792853390216539098923873949778950750048486802415445839023178594219388286806044700550679304653214807753310133260701007857122397061819) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7688628863 : Int) * (42676301189473109261661279163879267449876996376026051590898342064365677835730121830301048719529829543531312689404346881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (328122241091464179631561530308902642762420680136460301501708060894928954394353987382959031164146239217864965688032415706920626303 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanP6) = N3.frac (328122241091464179631561530308902642762420680136460301501708060894928954394353987382959031164146239217864965688032415706920626303) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (328122241091464179631561530308902642762420680136460301501708060894928954394353987382959031164146239217864965688032415706920626303 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (328122241091464179631561530308902642762420680136460301501708060894928954394353987382959031164146239217864965688032415706920626303 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanP6) / (13 : Rat)) = N3.frac (328122241091464179631561530308902642762420680136460301501708060894928954394353987382959031164146239217864965688032415706920626303) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((68792853390216539098923873949778950750048486802415445839023178594219388286806044700550679304653214807753310133260701007857122397061819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (328122241091464179631561530308902642762420680136460301501708060894928954394353987382959031164146239217864965688032415706920626303 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1081150936689155160691509652058715027817703477843634558955540150936031678172631601123443971720357398167344399425516521899598773394377622127647294937595460083977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanH0) - ((q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanP6) / (13 : Rat))) = N3.frac (1081150936689155160691509652058715027817703477843634558955540150936031678172631601123443971720357398167344399425516521899598773394377622127647294937595460083977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((68792853390216539098923873949778950750048486802415445839023178594219388286806044700550679304653214807753310133260701007857122397061819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (328122241091464179631561530308902642762420680136460301501708060894928954394353987382959031164146239217864965688032415706920626303 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1081150936689155160691509654332602158581550242690355963996235465279606991518301490530280833722215052120217531989422607867132211174181834345711935786555400363767 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanH0) + ((q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanP6) / (13 : Rat))) = N3.frac (1081150936689155160691509654332602158581550242690355963996235465279606991518301490530280833722215052120217531989422607867132211174181834345711935786555400363767) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((60067413 : Int) * 1099511627776 - (7688628863 : Int) * 8589934592) * (1099511627776 : Int) = (1 : Int) * 8589934592 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G027082F04AtanUp - q11EdgeS000G027082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1081150936689155160691509654332602158581550242690355963996235465279606991518301490530280833722215052120217531989422607867132211174181834345711935786555400363767 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1081150936829774324140493524395186205797583418932801567332579090770057716764626360505417176080534240532712527830317011979495972502507288410185476598177241341687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanH0) + ((q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G027082F04AtanUp - q11EdgeS000G027082F04AtanDown)) = N3.frac (1081150936829774324140493524395186205797583418932801567332579090770057716764626360505417176080534240532712527830317011979495972502507288410185476598177241341687) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G027082F04AtanSeries.lo = N3.frac (1081150936689155160691509652058715027817703477843634558955540150936031678172631601123443971720357398167344399425516521899598773394377622127647294937595460083977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6eb1773edd5e24f
  have hBridge52 : q11EdgeS000G027082F04AtanSeries.hi = N3.frac (1081150936829774324140493524395186205797583418932801567332579090770057716764626360505417176080534240532712527830317011979495972502507288410185476598177241341687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a5a420a245d98c2
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1081150936689155160691509652058715027817703477843634558955540150936031678172631601123443971720357398167344399425516521899598773394377622127647294937595460083977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1081150936689155160691509652058715027817703477843634558955540150936031678172631601123443971720357398167344399425516521899598773394377622127647294937595460083977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanH0) - ((q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanP6) / (13 : Rat))) = q11EdgeS000G027082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1081150936829774324140493524395186205797583418932801567332579090770057716764626360505417176080534240532712527830317011979495972502507288410185476598177241341687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1081150936829774324140493524395186205797583418932801567332579090770057716764626360505417176080534240532712527830317011979495972502507288410185476598177241341687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanH0) + ((q11EdgeS000G027082F04AtanDown * q11EdgeS000G027082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G027082F04AtanUp - q11EdgeS000G027082F04AtanDown)) = q11EdgeS000G027082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f5a46a4e2ddc2091 : q11EdgeS000G027082F04AtanShifted.lo = N3.frac (1081150936689155160691509652058715027817703477843634558955540150936031678172631601123443971720357398167344399425516521899598773394377622127647294937595460083977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b063dd0dd897ab9e : q11EdgeS000G027082F04AtanShifted.hi = N3.frac (1081150936829774324140493524395186205797583418932801567332579090770057716764626360505417176080534240532712527830317011979495972502507288410185476598177241341687) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F04AtanShifted_exact : atanS q11EdgeS000G027082F04AtanReduced = q11EdgeS000G027082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G027082F04AtanReduced q11EdgeS000G027082F04AtanRatio q11EdgeS000G027082F04AtanIndex q11EdgeS000G027082F04AtanSeries q11EdgeS000G027082F04AtanShifted
    q11EdgeS000G027082F04AtanIndex_exact q11EdgeS000G027082F04AtanRatio_exact q11EdgeS000G027082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F04AtanSeries.lo = N3.frac (1081150936689155160691509652058715027817703477843634558955540150936031678172631601123443971720357398167344399425516521899598773394377622127647294937595460083977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6eb1773edd5e24f
  have hBridge5 : q11EdgeS000G027082F04AtanSeries.hi = N3.frac (1081150936829774324140493524395186205797583418932801567332579090770057716764626360505417176080534240532712527830317011979495972502507288410185476598177241341687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a5a420a245d98c2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1081150936689155160691509652058715027817703477843634558955540150936031678172631601123443971720357398167344399425516521899598773394377622127647294937595460083977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1081150936689155160691509652058715027817703477843634558955540150936031678172631601123443971720357398167344399425516521899598773394377622127647294937595460083977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G027082F04AtanSeries.lo) = N3.frac (1081150936689155160691509652058715027817703477843634558955540150936031678172631601123443971720357398167344399425516521899598773394377622127647294937595460083977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1081150936829774324140493524395186205797583418932801567332579090770057716764626360505417176080534240532712527830317011979495972502507288410185476598177241341687 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1081150936829774324140493524395186205797583418932801567332579090770057716764626360505417176080534240532712527830317011979495972502507288410185476598177241341687 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G027082F04AtanSeries.hi) = N3.frac (1081150936829774324140493524395186205797583418932801567332579090770057716764626360505417176080534240532712527830317011979495972502507288410185476598177241341687) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G027082F04AtanShifted.lo = N3.frac (1081150936689155160691509652058715027817703477843634558955540150936031678172631601123443971720357398167344399425516521899598773394377622127647294937595460083977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5a46a4e2ddc2091
  have hBridge17 : q11EdgeS000G027082F04AtanShifted.hi = N3.frac (1081150936829774324140493524395186205797583418932801567332579090770057716764626360505417176080534240532712527830317011979495972502507288410185476598177241341687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b063dd0dd897ab9e
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1081150936689155160691509652058715027817703477843634558955540150936031678172631601123443971720357398167344399425516521899598773394377622127647294937595460083977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1081150936689155160691509652058715027817703477843634558955540150936031678172631601123443971720357398167344399425516521899598773394377622127647294937595460083977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G027082F04AtanSeries.lo) = q11EdgeS000G027082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1081150936829774324140493524395186205797583418932801567332579090770057716764626360505417176080534240532712527830317011979495972502507288410185476598177241341687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1081150936829774324140493524395186205797583418932801567332579090770057716764626360505417176080534240532712527830317011979495972502507288410185476598177241341687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G027082F04AtanSeries.hi) = q11EdgeS000G027082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G027082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fce474cb78794f43 : q11EdgeS000G027082F04AtanPositive.lo = N3.frac (4611653278079837149892670860193838011130042762834206326604934946421825491598113076025997137567005854686588742583178158784170324817591345373645915440832218081670788420306155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_922e7acccfd72dcd : q11EdgeS000G027082F04AtanPositive.hi = N3.frac (4611653278082519247598932416797039485596524529436259404341919070082321517046100227661729887240859640860123514997171775673213712802338331846886645374269563048731897825078593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F04AtanPositive_exact : atanP q11EdgeS000G027082F04AtanMagnitude = q11EdgeS000G027082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G027082F04AtanMagnitude q11EdgeS000G027082F04AtanReduced q11EdgeS000G027082F04AtanShifted q11EdgeS000G027082F04AtanPositive
    q11EdgeS000G027082F04AtanReduced_exact q11EdgeS000G027082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F04AtanMagnitude = N3.frac (2158854913612529968469) (15096369862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt7 : (1 : Int) * 15096369862500000000 < (2158854913612529968469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2143758543750029968468 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G027082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G027082F04AtanShifted.lo = N3.frac (1081150936689155160691509652058715027817703477843634558955540150936031678172631601123443971720357398167344399425516521899598773394377622127647294937595460083977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5a46a4e2ddc2091
  have hBridge24 : q11EdgeS000G027082F04AtanShifted.hi = N3.frac (1081150936829774324140493524395186205797583418932801567332579090770057716764626360505417176080534240532712527830317011979495972502507288410185476598177241341687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b063dd0dd897ab9e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1081150936829774324140493524395186205797583418932801567332579090770057716764626360505417176080534240532712527830317011979495972502507288410185476598177241341687 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4611653278079837149892670860193838011130042762834206326604934946421825491598113076025997137567005854686588742583178158784170324817591345373645915440832218081670788420306155557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082F04AtanShifted.hi) = N3.frac (4611653278079837149892670860193838011130042762834206326604934946421825491598113076025997137567005854686588742583178158784170324817591345373645915440832218081670788420306155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1081150936689155160691509652058715027817703477843634558955540150936031678172631601123443971720357398167344399425516521899598773394377622127647294937595460083977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4611653278082519247598932416797039485596524529436259404341919070082321517046100227661729887240859640860123514997171775673213712802338331846886645374269563048731897825078593499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082F04AtanShifted.lo) = N3.frac (4611653278082519247598932416797039485596524529436259404341919070082321517046100227661729887240859640860123514997171775673213712802338331846886645374269563048731897825078593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G027082F04AtanPositive.lo = N3.frac (4611653278079837149892670860193838011130042762834206326604934946421825491598113076025997137567005854686588742583178158784170324817591345373645915440832218081670788420306155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fce474cb78794f43
  have hBridge46 : q11EdgeS000G027082F04AtanPositive.hi = N3.frac (4611653278082519247598932416797039485596524529436259404341919070082321517046100227661729887240859640860123514997171775673213712802338331846886645374269563048731897825078593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_922e7acccfd72dcd
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4611653278079837149892670860193838011130042762834206326604934946421825491598113076025997137567005854686588742583178158784170324817591345373645915440832218081670788420306155557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4611653278079837149892670860193838011130042762834206326604934946421825491598113076025997137567005854686588742583178158784170324817591345373645915440832218081670788420306155557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082F04AtanShifted.hi) = q11EdgeS000G027082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4611653278082519247598932416797039485596524529436259404341919070082321517046100227661729887240859640860123514997171775673213712802338331846886645374269563048731897825078593499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4611653278082519247598932416797039485596524529436259404341919070082321517046100227661729887240859640860123514997171775673213712802338331846886645374269563048731897825078593499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082F04AtanShifted.lo) = q11EdgeS000G027082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G027082F04AtanValue_exact : atanI q11EdgeS000G027082F04AtanArgument = q11EdgeS000G027082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G027082F04AtanArgument q11EdgeS000G027082F04AtanMagnitude q11EdgeS000G027082F04AtanPositive q11EdgeS000G027082F04AtanValue
    q11EdgeS000G027082F04AtanMagnitude_exact q11EdgeS000G027082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F04AtanArgument = N3.frac (2158854913612529968469) (15096369862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt7 : (0 : Int) * 15096369862500000000 ≤ (2158854913612529968469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2158854913612529968469 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G027082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082F04AtanPositive.lo = N3.frac (4611653278079837149892670860193838011130042762834206326604934946421825491598113076025997137567005854686588742583178158784170324817591345373645915440832218081670788420306155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fce474cb78794f43
  have hBridge10 : q11EdgeS000G027082F04AtanPositive.hi = N3.frac (4611653278082519247598932416797039485596524529436259404341919070082321517046100227661729887240859640860123514997171775673213712802338331846886645374269563048731897825078593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_922e7acccfd72dcd
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1719420322632 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4611653278079837149892670860193838011130042762834206326604934946421825491598113076025997137567005854686588742583178158784170324817591345373645915440832218081670788420306155557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2063140991179339839519777513710535579715439255564018376010550035659279447825308170311327397572916728478720966663592066920834280289720536269836141458598016960112748749737951232 rfl
  have hInt13 : (4611653278079837149892670860193838011130042762834206326604934946421825491598113076025997137567005854686588742583178158784170324817591345373645915440832218081670788420306155557 : Int) * 1099511627776 < ((1719420322632 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 885856607474294371175105084161448496516533563716178692834947157858527489355663136183010628603490326698512847066926801051369546132467614331907529046670821439887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G027082F04AtanPositive.lo) = N3.frac (1719420322632) 1099511627776 := root129_rdn_cert (1719420322632 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1719420322634 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4611653278082519247598932416797039485596524529436259404341919070082321517046100227661729887240859640860123514997171775673213712802338331846886645374269563048731897825078593499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2063141007391625637222509439363219851930958362425901510185913370036145228382593464228298914080369701949309819478893901547709810571100820684195766594330683065878453218101428223 rfl
  have hInt17 : (4611653278082519247598932416797039485596524529436259404341919070082321517046100227661729887240859640860123514997171775673213712802338331846886645374269563048731897825078593499 : Int) * 1099511627776 ≤ (1719420322634 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 885856591262008573472373158508764224301014456854295558659583823481661708798377842266039112096037353227923994251624966424494015851087329917547903910938155334121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G027082F04AtanPositive.hi) = N3.frac (1719420322634) 1099511627776 := root129_rup_cert (1719420322634 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G027082F04AtanValue.lo = N3.frac (214927540329) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G027082F04AtanValue.hi = N3.frac (859710161317) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1719420322632 : Int) * 137438953472 = (214927540329 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G027082F04AtanPositive.lo) = q11EdgeS000G027082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1719420322634 : Int) * 549755813888 = (859710161317 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G027082F04AtanPositive.hi) = q11EdgeS000G027082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G027082F04 : EV := ⟨⟨((1790374633291 : Rat) / 274877906944), ((3580749266693 : Rat) / 549755813888)⟩, ⟨((4249190870427 : Rat) / 2199023255552), ((4249190870491 : Rat) / 2199023255552)⟩, ⟨((214927540329 : Rat) / 137438953472), ((859710161317 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G027082F04AtU_exact : edge q11EdgeS000G027082F04U q11EdgeS000G027082Y = q11EdgeS000G027082F04 := by
  refine q11Edge082_exact q11EdgeS000G027082F04U q11EdgeS000G027082Y q11EdgeS000G027082F04LogArgument q11EdgeS000G027082F04AtanArgument q11EdgeS000G027082F04LogValue q11EdgeS000G027082F04AtanValue q11EdgeS000G027082F04
    q11EdgeS000G027082F04LogArgument_exact q11EdgeS000G027082F04AtanArgument_exact q11EdgeS000G027082F04LogValue_exact q11EdgeS000G027082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F04U = N3.frac (2158854913612529968469) (312639066994466405000) := rfl
  have hBridge5 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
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
  have hInt17 : 0 < (312639066994466405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312639066994466404999 rfl
  have hInt18 : (0 : Int) * 312639066994466405000 ≤ (2158854913612529968469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2158854913612529968469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G027082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62527813398893281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62527813398893280 rfl
  have hInt22 : (0 : Int) * 62527813398893281 ≤ (3019273972500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3019273972500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G027082F04LogValue.lo = N3.frac (4249190870427) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G027082F04LogValue.hi = N3.frac (4249190870491) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4249190870427 : Int) * (2199023255552 : Int) = (4249190870427 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F04LogValue.lo) = N3.frac (4249190870427) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4249190870491 : Int) * (2199023255552 : Int) = (4249190870491 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F04LogValue.hi) = N3.frac (4249190870491) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G027082F04AtanValue.lo = N3.frac (214927540329) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G027082F04AtanValue.hi = N3.frac (859710161317) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4249190870427 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050167614875 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F04LogValue.lo) - (1 : Rat)) = N3.frac (2050167614875) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5500004631319290767137549844480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2158854913612529968469 : Int) * (2050167614875 : Int) * (5500004631319290767137549844480 : Int) = (35408115432817397882964389483011 : Int) * 312639066994466405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F04LogValue.lo) - (1 : Rat))) = N3.frac (35408115432817397882964389483011) (5500004631319290767137549844480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268554913638637244489138176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3019273972500000 : Int) * (214927540329 : Int) * (268554913638637244489138176 : Int) = (20278910265274805842265625 : Int) * 62527813398893281 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G027082Y * q11EdgeS000G027082F04AtanValue.lo) = N3.frac (20278910265274805842265625) (268554913638637244489138176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5500004631319290767137549844480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268554913638637244489138176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5500004631319290767137549844480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((35408115432817397882964389483011 : Int) * 268554913638637244489138176 + (20278910265274805842265625 : Int) * 5500004631319290767137549844480) * (5500004631319290767137549844480 : Int) = (35823427515050225906613989483011 : Int) * 5500004631319290767137549844480 * 268554913638637244489138176 := rfl
  have hBridge57 : ((q11EdgeS000G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F04AtanValue.lo)) = N3.frac (35823427515050225906613989483011) (5500004631319290767137549844480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4249190870491 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050167614939 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F04LogValue.hi) - (1 : Rat)) = N3.frac (2050167614939) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2158854913612529968469 : Int) * (2050167614939 : Int) * (687500578914911345892193730560000 : Int) = (4426014429240341449841750603358391 : Int) * 312639066994466405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F04LogValue.hi) - (1 : Rat))) = N3.frac (4426014429240341449841750603358391) (687500578914911345892193730560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074219654554548977956552704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3019273972500000 : Int) * (859710161317 : Int) * (1074219654554548977956552704 : Int) = (81115641061193575680703125 : Int) * 62527813398893281 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G027082Y * q11EdgeS000G027082F04AtanValue.hi) = N3.frac (81115641061193575680703125) (1074219654554548977956552704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074219654554548977956552704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4426014429240341449841750603358391 : Int) * 1074219654554548977956552704 + (81115641061193575680703125 : Int) * 687500578914911345892193730560000) * (687500578914911345892193730560000 : Int) = (4477928439519505338277400603358391 : Int) * 687500578914911345892193730560000 * 1074219654554548977956552704 := rfl
  have hBridge77 : ((q11EdgeS000G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F04AtanValue.hi)) = N3.frac (4477928439519505338277400603358391) (687500578914911345892193730560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5500004631319290767137549844480 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7161498533164 : Int) * 5500004631319290767137549844480 ≤ (35823427515050225906613989483011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113181985301434690312985378816 rfl
  have hInt80 : (35823427515050225906613989483011 : Int) * 1099511627776 < ((7161498533164 : Int)+1) * 5500004631319290767137549844480 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5386822646017856076824564465663 rfl
  have hBridge81 : (rdn ((q11EdgeS000G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F04AtanValue.lo))) = N3.frac (7161498533164) 1099511627776 := root129_rdn_cert (7161498533164 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687500578914911345892193730560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7161498533386 : Int)-1) * 687500578914911345892193730560000 < (4477928439519505338277400603358391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58823477464411506897165972668415 rfl
  have hInt84 : (4477928439519505338277400603358391 : Int) * 1099511627776 ≤ (7161498533386 : Int) * 687500578914911345892193730560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 628677101450499838995027757891584 rfl
  have hBridge85 : (rup ((q11EdgeS000G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F04AtanValue.hi))) = N3.frac (7161498533386) 1099511627776 := root129_rup_cert (7161498533386 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G027082F04.g.lo = N3.frac (1790374633291) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7161498533164 : Int) * 274877906944 = (1790374633291 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F04AtanValue.lo))) = q11EdgeS000G027082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G027082F04.g.hi = N3.frac (3580749266693) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7161498533386 : Int) * 549755813888 = (3580749266693 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F04AtanValue.hi))) = q11EdgeS000G027082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G027082F04.l.lo = N3.frac (4249190870427) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4249190870427 : Int) * 2199023255552 = (4249190870427 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F04LogValue.lo) = q11EdgeS000G027082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G027082F04.l.hi = N3.frac (4249190870491) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4249190870491 : Int) * 2199023255552 = (4249190870491 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F04LogValue.hi) = q11EdgeS000G027082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G027082F04.a.lo = N3.frac (214927540329) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214927540329 : Int) * 137438953472 = (214927540329 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G027082F04AtanValue.lo = q11EdgeS000G027082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G027082F04.a.hi = N3.frac (859710161317) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (859710161317 : Int) * 549755813888 = (859710161317 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G027082F04AtanValue.hi = q11EdgeS000G027082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G027082F04_exact : edge (q11EdgeS000G027082X + frequencyEdge 4) q11EdgeS000G027082Y = q11EdgeS000G027082F04 := by
  rw [q11EdgeS000G027082F04U_exact]
  exact q11EdgeS000G027082F04AtU_exact

end Li2Lean.P0.Q11Data
end
