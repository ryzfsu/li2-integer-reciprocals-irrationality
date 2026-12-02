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
def q11EdgeS000G027082P02U : Rat := ((595659578640197943469 : Rat) / 312639066994466405000)
def q11EdgeS000G027082P02LogArgument : Rat := ((355038234008843556365184448985936919753961 : Rat) / 97743186211170453044118890673624025000000)
def q11EdgeS000G027082P02AtanArgument : Rat := ((595659578640197943469 : Rat) / 15096369862500000000)
theorem q11EdgeS000G027082P02U_exact : q11EdgeS000G027082X - pinnedEdge 2 = q11EdgeS000G027082P02U := by
  have hBridge1 : q11EdgeS000G027082X = N3.frac (751979112137431145969) (312639066994466405000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751979112137431145969 : Int) * 32 - (16 : Int) * 312639066994466405000) * (312639066994466405000 : Int) = (595659578640197943469 : Int) * 312639066994466405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G027082X - pinnedEdge 2) = N3.frac (595659578640197943469) (312639066994466405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G027082P02U = N3.frac (595659578640197943469) (312639066994466405000) := rfl
  have hInt9 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (595659578640197943469 : Int) * 312639066994466405000 = (595659578640197943469 : Int) * 312639066994466405000 := rfl
  have hBridge12 : (q11EdgeS000G027082X - pinnedEdge 2) = q11EdgeS000G027082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G027082P02LogArgument_exact : q11EdgeS000G027082P02U ^ 2 + q11EdgeS000G027082Y ^ 2 = q11EdgeS000G027082P02LogArgument := by
  have hBridge1 : q11EdgeS000G027082P02U = N3.frac (595659578640197943469) (312639066994466405000) := rfl
  have hInt2 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595659578640197943469 : Int) * (595659578640197943469 : Int) * (97743186211170453044118890673624025000000 : Int) = (354810333625818158096278198985936919753961 : Int) * 312639066994466405000 * 312639066994466405000 := rfl
  have hBridge6 : (q11EdgeS000G027082P02U * q11EdgeS000G027082P02U) = N3.frac (354810333625818158096278198985936919753961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P02U ^ 2) = (q11EdgeS000G027082P02U * q11EdgeS000G027082P02U) := pow_two q11EdgeS000G027082P02U
  have hBridge8 : (q11EdgeS000G027082P02U ^ 2) = N3.frac (354810333625818158096278198985936919753961) (97743186211170453044118890673624025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((354810333625818158096278198985936919753961 : Int) * 3909727448446818121764755626944961 + (9116015321015930756250000000000 : Int) * 97743186211170453044118890673624025000000) * (97743186211170453044118890673624025000000 : Int) = (355038234008843556365184448985936919753961 : Int) * 97743186211170453044118890673624025000000 * 3909727448446818121764755626944961 := rfl
  have hBridge21 : ((q11EdgeS000G027082P02U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = N3.frac (355038234008843556365184448985936919753961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G027082P02LogArgument = N3.frac (355038234008843556365184448985936919753961) (97743186211170453044118890673624025000000) := rfl
  have hInt23 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (355038234008843556365184448985936919753961 : Int) * 97743186211170453044118890673624025000000 = (355038234008843556365184448985936919753961 : Int) * 97743186211170453044118890673624025000000 := rfl
  have hBridge26 : ((q11EdgeS000G027082P02U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = q11EdgeS000G027082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G027082P02AtanArgument_exact : q11EdgeS000G027082P02U / q11EdgeS000G027082Y = q11EdgeS000G027082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G027082P02U = N3.frac (595659578640197943469) (312639066994466405000) := rfl
  have hBridge2 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3019273972500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (595659578640197943469 : Int) * 62527813398893281 * (15096369862500000000 : Int) = (595659578640197943469 : Int) * 312639066994466405000 * (3019273972500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G027082P02U / q11EdgeS000G027082Y) = N3.frac (595659578640197943469) (15096369862500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G027082P02AtanArgument = N3.frac (595659578640197943469) (15096369862500000000) := rfl
  have hInt10 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (595659578640197943469 : Int) * 15096369862500000000 = (595659578640197943469 : Int) * 15096369862500000000 := rfl
  have hBridge13 : (q11EdgeS000G027082P02U / q11EdgeS000G027082Y) = q11EdgeS000G027082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G027082P02LogK : Int := 2
def q11EdgeS000G027082P02LogDown : Rat := ((499227467573 : Rat) / 549755813888)
def q11EdgeS000G027082P02LogUp : Rat := ((998454935147 : Rat) / 1099511627776)
def q11EdgeS000G027082P02LogY : Rat := ((-50528346315 : Rat) / 1048983281461)
theorem q11EdgeS000G027082P02LogK_exact : logRed q11EdgeS000G027082P02LogArgument = q11EdgeS000G027082P02LogK := by
  have hBridge1 : q11EdgeS000G027082P02LogArgument = N3.frac (355038234008843556365184448985936919753961) (97743186211170453044118890673624025000000) := rfl
  have hInt2 : (97743186211170453044118890673624025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (46626014538001765812027825256898458751641 : Int) * 355038234008843556365184448985936919753961 + (-169362371968092832510144679029508254842597 : Int) * 97743186211170453044118890673624025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G027082P02LogArgument.num = (355038234008843556365184448985936919753961 : Int) ∧ q11EdgeS000G027082P02LogArgument.den = (97743186211170453044118890673624025000000 : Nat) := N3.canonical hInt2 (46626014538001765812027825256898458751641) (-169362371968092832510144679029508254842597) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 355038234008843556365184448985936919753961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (355038234008843556365184448985936919753961 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 355038234008843556365184448985936919753961 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97743186211170453044118890673624025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97743186211170453044118890673624025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97743186211170453044118890673624025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390972744844681812176475562694496100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (355038234008843556365184448985936919753961 : Int) * 1 * (390972744844681812176475562694496100000000 : Int) = (355038234008843556365184448985936919753961 : Int) * 97743186211170453044118890673624025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G027082P02LogArgument / pow2z (2 : Int)) = N3.frac (355038234008843556365184448985936919753961) (390972744844681812176475562694496100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (390972744844681812176475562694496100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390972744844681812176475562694496099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (355038234008843556365184448985936919753961 : Int) * 3 ≤ (4 : Int) * 390972744844681812176475562694496100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 498776277352196579610348903820173640738117 rfl
  have hBridge42 : (q11EdgeS000G027082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (390972744844681812176475562694496100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390972744844681812176475562694496099999999 rfl
  have hInt45 : (2 : Int) * 390972744844681812176475562694496100000000 ≤ (355038234008843556365184448985936919753961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 283169212337167044742602221568818559261883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G027082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G027082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G027082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 355038234008843556365184448985936919753961 : Int) - (Nat.log2 97743186211170453044118890673624025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G027082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G027082P02LogDown_exact : rdn (q11EdgeS000G027082P02LogArgument / pow2z q11EdgeS000G027082P02LogK) = q11EdgeS000G027082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G027082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G027082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P02LogArgument = N3.frac (355038234008843556365184448985936919753961) (97743186211170453044118890673624025000000) := rfl
  have hInt10 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390972744844681812176475562694496100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (355038234008843556365184448985936919753961 : Int) * 1 * (390972744844681812176475562694496100000000 : Int) = (355038234008843556365184448985936919753961 : Int) * 97743186211170453044118890673624025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P02LogArgument / pow2z q11EdgeS000G027082P02LogK) = N3.frac (355038234008843556365184448985936919753961) (390972744844681812176475562694496100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390972744844681812176475562694496100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998454935146 : Int) * 390972744844681812176475562694496100000000 ≤ (355038234008843556365184448985936919753961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29596018744098342022174634483217933620736 rfl
  have hInt18 : (355038234008843556365184448985936919753961 : Int) * 1099511627776 < ((998454935146 : Int)+1) * 390972744844681812176475562694496100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361376726100583470154300928211278166379263 rfl
  have hBridge19 : (rdn (q11EdgeS000G027082P02LogArgument / pow2z q11EdgeS000G027082P02LogK)) = N3.frac (998454935146) 1099511627776 := root129_rdn_cert (998454935146 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082P02LogDown = N3.frac (499227467573) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998454935146 : Int) * 549755813888 = (499227467573 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G027082P02LogArgument / pow2z q11EdgeS000G027082P02LogK)) = q11EdgeS000G027082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082P02LogUp_exact : rup (q11EdgeS000G027082P02LogArgument / pow2z q11EdgeS000G027082P02LogK) = q11EdgeS000G027082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G027082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G027082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P02LogArgument = N3.frac (355038234008843556365184448985936919753961) (97743186211170453044118890673624025000000) := rfl
  have hInt10 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390972744844681812176475562694496100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (355038234008843556365184448985936919753961 : Int) * 1 * (390972744844681812176475562694496100000000 : Int) = (355038234008843556365184448985936919753961 : Int) * 97743186211170453044118890673624025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P02LogArgument / pow2z q11EdgeS000G027082P02LogK) = N3.frac (355038234008843556365184448985936919753961) (390972744844681812176475562694496100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390972744844681812176475562694496100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998454935147 : Int)-1) * 390972744844681812176475562694496100000000 < (355038234008843556365184448985936919753961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29596018744098342022174634483217933620735 rfl
  have hInt18 : (355038234008843556365184448985936919753961 : Int) * 1099511627776 ≤ (998454935147 : Int) * 390972744844681812176475562694496100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361376726100583470154300928211278166379264 rfl
  have hBridge19 : (rup (q11EdgeS000G027082P02LogArgument / pow2z q11EdgeS000G027082P02LogK)) = N3.frac (998454935147) 1099511627776 := root129_rup_cert (998454935147 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082P02LogUp = N3.frac (998454935147) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998454935147 : Int) * 1099511627776 = (998454935147 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G027082P02LogArgument / pow2z q11EdgeS000G027082P02LogK)) = q11EdgeS000G027082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082P02LogY_exact : logCoordinate q11EdgeS000G027082P02LogDown = q11EdgeS000G027082P02LogY := by
  have hBridge1 : q11EdgeS000G027082P02LogDown = N3.frac (499227467573) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((499227467573 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-50528346315 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G027082P02LogDown - (1 : Rat)) = N3.frac (-50528346315) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((499227467573 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1048983281461 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G027082P02LogDown + (1 : Rat)) = N3.frac (1048983281461) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50528346315 : Int) * 549755813888 * (1048983281461 : Int) = (-50528346315 : Int) * 549755813888 * (1048983281461 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G027082P02LogDown - (1 : Rat)) / (q11EdgeS000G027082P02LogDown + (1 : Rat))) = N3.frac (-50528346315) (1048983281461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G027082P02LogDown = ((q11EdgeS000G027082P02LogDown - (1 : Rat)) / (q11EdgeS000G027082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G027082P02LogDown = N3.frac (-50528346315) (1048983281461) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G027082P02LogY = N3.frac (-50528346315) (1048983281461) := rfl
  have hInt23 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50528346315 : Int) * 1048983281461 = (-50528346315 : Int) * 1048983281461 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G027082P02LogDown = q11EdgeS000G027082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G027082P02LogH0 : Rat := ((124311875260424986318310874314350013038190207546592333813731976369002371910286512751987104536271132501734596458137266901052 : Rat) / 124215671210468853635343225336503222725502094541382545856420548228629199673968514409329012739446609070689194936841658958277)
def q11EdgeS000G027082P02LogH1 : Rat := ((113043199241285589927099806847508918034680970961843151511259593566399076507890157956029243404772557 : Rat) / 338657355010628584285519028335492364104932938643519623279392563841070502618488592182415424460223111)
def q11EdgeS000G027082P02LogH2 : Rat := ((102759643860456426047874226634603837348272183436444368211052768122148037472 : Rat) / 512946568322858681204556152162588343476829114951536986360888936325677362985)
def q11EdgeS000G027082P02LogH3 : Rat := ((13342938111912458392829240067857257664193154998151 : Rat) / 93231997968899070086579719939418350891940945696957)
def q11EdgeS000G027082P02LogH4 : Rat := ((12127003196663520175952756 : Rat) / 108936226553684067083157579)
def q11EdgeS000G027082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082P02LogP1 : Rat := ((2553113781328574079225 : Rat) / 1100365924784687546294521)
def q11EdgeS000G027082P02LogP2 : Rat := ((6518389980409889980605427524988556576600625 : Rat) / 1210805168427260650475061297914524037557674619441)
def q11EdgeS000G027082P02LogP3 : Rat := ((16642191291058584124020185125905987120077823476531493539934515625 : Rat) / 1332328748890542029102743252370359333706049649224771393145166068378382761)
def q11EdgeS000G027082P02LogP4 : Rat := ((42489407936708045885129636021203931359737793322312166596462709566345347363280750390625 : Rat) / 1466049155890167031539043412707759151969406660794457243633734042602036807872244987802664175152481)
def q11EdgeS000G027082P02LogP5 : Rat := ((108480292963701005812524069951605285641351103000200914999708883433884377096234618752578574837891668447265625 : Rat) / 1613190535200894203056405523850691204227299929108864231901565561410768826934656031289987178434371546372586947231709856601)
def q11EdgeS000G027082P02LogP6 : Rat := ((276962530968186183078122609720707927100873121569613454107795511919204643042338783715997357775158483019619747555437413203369140625 : Rat) / 1775099895120236998144740067190528976647864555257944118865553709427425580185758350985494642770751202392269929015959653962749445369881009821983121)
theorem q11EdgeS000G027082P02LogH6_exact : hsum (q11EdgeS000G027082P02LogY ^ 2) 6 0 = q11EdgeS000G027082P02LogH6 := by
  have hBridge1 : q11EdgeS000G027082P02LogY = N3.frac (-50528346315) (1048983281461) := rfl
  have hInt2 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50528346315 : Int) * (-50528346315 : Int) * (1100365924784687546294521 : Int) = (2553113781328574079225 : Int) * 1048983281461 * 1048983281461 := rfl
  have hBridge6 : (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) = N3.frac (2553113781328574079225) (1100365924784687546294521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P02LogY ^ 2) = (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) := pow_two q11EdgeS000G027082P02LogY
  have hBridge8 : (q11EdgeS000G027082P02LogY ^ 2) = N3.frac (2553113781328574079225) (1100365924784687546294521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G027082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G027082P02LogH5_exact : hsum (q11EdgeS000G027082P02LogY ^ 2) 5 1 = q11EdgeS000G027082P02LogH5 := by
  have hBridge1 : q11EdgeS000G027082P02LogY = N3.frac (-50528346315) (1048983281461) := rfl
  have hInt2 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50528346315 : Int) * (-50528346315 : Int) * (1100365924784687546294521 : Int) = (2553113781328574079225 : Int) * 1048983281461 * 1048983281461 := rfl
  have hBridge6 : (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) = N3.frac (2553113781328574079225) (1100365924784687546294521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P02LogY ^ 2) = (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) := pow_two q11EdgeS000G027082P02LogY
  have hBridge8 : (q11EdgeS000G027082P02LogY ^ 2) = N3.frac (2553113781328574079225) (1100365924784687546294521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2553113781328574079225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1100365924784687546294521 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G027082P02LogY ^ 2) * q11EdgeS000G027082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082P02LogY ^ 2) * q11EdgeS000G027082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082P02LogY ^ 2) * q11EdgeS000G027082P02LogH6)) = q11EdgeS000G027082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P02LogY ^ 2) 5 0 q11EdgeS000G027082P02LogH6 q11EdgeS000G027082P02LogH5 q11EdgeS000G027082P02LogH6_exact hBridge32
theorem q11EdgeS000G027082P02LogH4_exact : hsum (q11EdgeS000G027082P02LogY ^ 2) 4 2 = q11EdgeS000G027082P02LogH4 := by
  have hBridge1 : q11EdgeS000G027082P02LogY = N3.frac (-50528346315) (1048983281461) := rfl
  have hInt2 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50528346315 : Int) * (-50528346315 : Int) * (1100365924784687546294521 : Int) = (2553113781328574079225 : Int) * 1048983281461 * 1048983281461 := rfl
  have hBridge6 : (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) = N3.frac (2553113781328574079225) (1100365924784687546294521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P02LogY ^ 2) = (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) := pow_two q11EdgeS000G027082P02LogY
  have hBridge8 : (q11EdgeS000G027082P02LogY ^ 2) = N3.frac (2553113781328574079225) (1100365924784687546294521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P02LogH4 = N3.frac (12127003196663520175952756) (108936226553684067083157579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12104025172631563009239731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2553113781328574079225 : Int) * (1 : Int) * (12104025172631563009239731 : Int) = (2553113781328574079225 : Int) * 1100365924784687546294521 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G027082P02LogY ^ 2) * q11EdgeS000G027082P02LogH5) = N3.frac (2553113781328574079225) (12104025172631563009239731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12104025172631563009239731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108936226553684067083157579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12104025172631563009239731 + (2553113781328574079225 : Int) * 9) * (108936226553684067083157579 : Int) = (12127003196663520175952756 : Int) * 9 * 12104025172631563009239731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082P02LogY ^ 2) * q11EdgeS000G027082P02LogH5)) = N3.frac (12127003196663520175952756) (108936226553684067083157579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108936226553684067083157579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108936226553684067083157579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12127003196663520175952756 : Int) * 108936226553684067083157579 = (12127003196663520175952756 : Int) * 108936226553684067083157579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082P02LogY ^ 2) * q11EdgeS000G027082P02LogH5)) = q11EdgeS000G027082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P02LogY ^ 2) 4 1 q11EdgeS000G027082P02LogH5 q11EdgeS000G027082P02LogH4 q11EdgeS000G027082P02LogH5_exact hBridge32
theorem q11EdgeS000G027082P02LogH3_exact : hsum (q11EdgeS000G027082P02LogY ^ 2) 3 3 = q11EdgeS000G027082P02LogH3 := by
  have hBridge1 : q11EdgeS000G027082P02LogY = N3.frac (-50528346315) (1048983281461) := rfl
  have hInt2 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50528346315 : Int) * (-50528346315 : Int) * (1100365924784687546294521 : Int) = (2553113781328574079225 : Int) * 1048983281461 * 1048983281461 := rfl
  have hBridge6 : (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) = N3.frac (2553113781328574079225) (1100365924784687546294521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P02LogY ^ 2) = (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) := pow_two q11EdgeS000G027082P02LogY
  have hBridge8 : (q11EdgeS000G027082P02LogY ^ 2) = N3.frac (2553113781328574079225) (1100365924784687546294521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P02LogH3 = N3.frac (13342938111912458392829240067857257664193154998151) (93231997968899070086579719939418350891940945696957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P02LogH4 = N3.frac (12127003196663520175952756) (108936226553684067083157579) := rfl
  have hInt19 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108936226553684067083157579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13318856852699867155225674277059764413134420813851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2553113781328574079225 : Int) * (12127003196663520175952756 : Int) * (13318856852699867155225674277059764413134420813851 : Int) = (3440179887513033943366541542499035865533454900 : Int) * 1100365924784687546294521 * 108936226553684067083157579 := rfl
  have hBridge23 : ((q11EdgeS000G027082P02LogY ^ 2) * q11EdgeS000G027082P02LogH4) = N3.frac (3440179887513033943366541542499035865533454900) (13318856852699867155225674277059764413134420813851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13318856852699867155225674277059764413134420813851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93231997968899070086579719939418350891940945696957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13318856852699867155225674277059764413134420813851 + (3440179887513033943366541542499035865533454900 : Int) * 7) * (93231997968899070086579719939418350891940945696957 : Int) = (13342938111912458392829240067857257664193154998151 : Int) * 7 * 13318856852699867155225674277059764413134420813851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082P02LogY ^ 2) * q11EdgeS000G027082P02LogH4)) = N3.frac (13342938111912458392829240067857257664193154998151) (93231997968899070086579719939418350891940945696957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93231997968899070086579719939418350891940945696957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93231997968899070086579719939418350891940945696957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13342938111912458392829240067857257664193154998151 : Int) * 93231997968899070086579719939418350891940945696957 = (13342938111912458392829240067857257664193154998151 : Int) * 93231997968899070086579719939418350891940945696957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082P02LogY ^ 2) * q11EdgeS000G027082P02LogH4)) = q11EdgeS000G027082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P02LogY ^ 2) 3 2 q11EdgeS000G027082P02LogH4 q11EdgeS000G027082P02LogH3 q11EdgeS000G027082P02LogH4_exact hBridge32
theorem q11EdgeS000G027082P02LogH2_exact : hsum (q11EdgeS000G027082P02LogY ^ 2) 2 4 = q11EdgeS000G027082P02LogH2 := by
  have hBridge1 : q11EdgeS000G027082P02LogY = N3.frac (-50528346315) (1048983281461) := rfl
  have hInt2 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50528346315 : Int) * (-50528346315 : Int) * (1100365924784687546294521 : Int) = (2553113781328574079225 : Int) * 1048983281461 * 1048983281461 := rfl
  have hBridge6 : (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) = N3.frac (2553113781328574079225) (1100365924784687546294521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P02LogY ^ 2) = (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) := pow_two q11EdgeS000G027082P02LogY
  have hBridge8 : (q11EdgeS000G027082P02LogY ^ 2) = N3.frac (2553113781328574079225) (1100365924784687546294521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P02LogH2 = N3.frac (102759643860456426047874226634603837348272183436444368211052768122148037472) (512946568322858681204556152162588343476829114951536986360888936325677362985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P02LogH3 = N3.frac (13342938111912458392829240067857257664193154998151) (93231997968899070086579719939418350891940945696957) := rfl
  have hInt19 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93231997968899070086579719939418350891940945696957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102589313664571736240911230432517668695365822990307397272177787265135472597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2553113781328574079225 : Int) * (13342938111912458392829240067857257664193154998151 : Int) * (102589313664571736240911230432517668695365822990307397272177787265135472597 : Int) = (34066039176937961392599240417233730581272089227394187774996171402512975 : Int) * 1100365924784687546294521 * 93231997968899070086579719939418350891940945696957 := rfl
  have hBridge23 : ((q11EdgeS000G027082P02LogY ^ 2) * q11EdgeS000G027082P02LogH3) = N3.frac (34066039176937961392599240417233730581272089227394187774996171402512975) (102589313664571736240911230432517668695365822990307397272177787265135472597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102589313664571736240911230432517668695365822990307397272177787265135472597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (512946568322858681204556152162588343476829114951536986360888936325677362985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 102589313664571736240911230432517668695365822990307397272177787265135472597 + (34066039176937961392599240417233730581272089227394187774996171402512975 : Int) * 5) * (512946568322858681204556152162588343476829114951536986360888936325677362985 : Int) = (102759643860456426047874226634603837348272183436444368211052768122148037472 : Int) * 5 * 102589313664571736240911230432517668695365822990307397272177787265135472597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082P02LogY ^ 2) * q11EdgeS000G027082P02LogH3)) = N3.frac (102759643860456426047874226634603837348272183436444368211052768122148037472) (512946568322858681204556152162588343476829114951536986360888936325677362985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (512946568322858681204556152162588343476829114951536986360888936325677362985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (512946568322858681204556152162588343476829114951536986360888936325677362985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102759643860456426047874226634603837348272183436444368211052768122148037472 : Int) * 512946568322858681204556152162588343476829114951536986360888936325677362985 = (102759643860456426047874226634603837348272183436444368211052768122148037472 : Int) * 512946568322858681204556152162588343476829114951536986360888936325677362985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082P02LogY ^ 2) * q11EdgeS000G027082P02LogH3)) = q11EdgeS000G027082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P02LogY ^ 2) 2 3 q11EdgeS000G027082P02LogH3 q11EdgeS000G027082P02LogH2 q11EdgeS000G027082P02LogH3_exact hBridge32
theorem q11EdgeS000G027082P02LogH1_exact : hsum (q11EdgeS000G027082P02LogY ^ 2) 1 5 = q11EdgeS000G027082P02LogH1 := by
  have hBridge1 : q11EdgeS000G027082P02LogY = N3.frac (-50528346315) (1048983281461) := rfl
  have hInt2 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50528346315 : Int) * (-50528346315 : Int) * (1100365924784687546294521 : Int) = (2553113781328574079225 : Int) * 1048983281461 * 1048983281461 := rfl
  have hBridge6 : (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) = N3.frac (2553113781328574079225) (1100365924784687546294521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P02LogY ^ 2) = (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) := pow_two q11EdgeS000G027082P02LogY
  have hBridge8 : (q11EdgeS000G027082P02LogY ^ 2) = N3.frac (2553113781328574079225) (1100365924784687546294521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P02LogH1 = N3.frac (113043199241285589927099806847508918034680970961843151511259593566399076507890157956029243404772557) (338657355010628584285519028335492364104932938643519623279392563841070502618488592182415424460223111) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P02LogH2 = N3.frac (102759643860456426047874226634603837348272183436444368211052768122148037472) (512946568322858681204556152162588343476829114951536986360888936325677362985) := rfl
  have hInt19 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (512946568322858681204556152162588343476829114951536986360888936325677362985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (112885785003542861428506342778497454701644312881173207759797521280356834206162864060805141486741037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2553113781328574079225 : Int) * (102759643860456426047874226634603837348272183436444368211052768122148037472 : Int) * (112885785003542861428506342778497454701644312881173207759797521280356834206162864060805141486741037 : Int) = (52471412580909499531154689670487777678886026889981250487357428680747433909097965074700639343840 : Int) * 1100365924784687546294521 * 512946568322858681204556152162588343476829114951536986360888936325677362985 := rfl
  have hBridge23 : ((q11EdgeS000G027082P02LogY ^ 2) * q11EdgeS000G027082P02LogH2) = N3.frac (52471412580909499531154689670487777678886026889981250487357428680747433909097965074700639343840) (112885785003542861428506342778497454701644312881173207759797521280356834206162864060805141486741037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (112885785003542861428506342778497454701644312881173207759797521280356834206162864060805141486741037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (338657355010628584285519028335492364104932938643519623279392563841070502618488592182415424460223111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 112885785003542861428506342778497454701644312881173207759797521280356834206162864060805141486741037 + (52471412580909499531154689670487777678886026889981250487357428680747433909097965074700639343840 : Int) * 3) * (338657355010628584285519028335492364104932938643519623279392563841070502618488592182415424460223111 : Int) = (113043199241285589927099806847508918034680970961843151511259593566399076507890157956029243404772557 : Int) * 3 * 112885785003542861428506342778497454701644312881173207759797521280356834206162864060805141486741037 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082P02LogY ^ 2) * q11EdgeS000G027082P02LogH2)) = N3.frac (113043199241285589927099806847508918034680970961843151511259593566399076507890157956029243404772557) (338657355010628584285519028335492364104932938643519623279392563841070502618488592182415424460223111) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (338657355010628584285519028335492364104932938643519623279392563841070502618488592182415424460223111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (338657355010628584285519028335492364104932938643519623279392563841070502618488592182415424460223111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (113043199241285589927099806847508918034680970961843151511259593566399076507890157956029243404772557 : Int) * 338657355010628584285519028335492364104932938643519623279392563841070502618488592182415424460223111 = (113043199241285589927099806847508918034680970961843151511259593566399076507890157956029243404772557 : Int) * 338657355010628584285519028335492364104932938643519623279392563841070502618488592182415424460223111 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082P02LogY ^ 2) * q11EdgeS000G027082P02LogH2)) = q11EdgeS000G027082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P02LogY ^ 2) 1 4 q11EdgeS000G027082P02LogH2 q11EdgeS000G027082P02LogH1 q11EdgeS000G027082P02LogH2_exact hBridge32
theorem q11EdgeS000G027082P02LogH0_exact : hsum (q11EdgeS000G027082P02LogY ^ 2) 0 6 = q11EdgeS000G027082P02LogH0 := by
  have hBridge1 : q11EdgeS000G027082P02LogY = N3.frac (-50528346315) (1048983281461) := rfl
  have hInt2 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50528346315 : Int) * (-50528346315 : Int) * (1100365924784687546294521 : Int) = (2553113781328574079225 : Int) * 1048983281461 * 1048983281461 := rfl
  have hBridge6 : (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) = N3.frac (2553113781328574079225) (1100365924784687546294521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P02LogY ^ 2) = (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) := pow_two q11EdgeS000G027082P02LogY
  have hBridge8 : (q11EdgeS000G027082P02LogY ^ 2) = N3.frac (2553113781328574079225) (1100365924784687546294521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P02LogH0 = N3.frac (124311875260424986318310874314350013038190207546592333813731976369002371910286512751987104536271132501734596458137266901052) (124215671210468853635343225336503222725502094541382545856420548228629199673968514409329012739446609070689194936841658958277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P02LogH1 = N3.frac (113043199241285589927099806847508918034680970961843151511259593566399076507890157956029243404772557) (338657355010628584285519028335492364104932938643519623279392563841070502618488592182415424460223111) := rfl
  have hInt19 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (338657355010628584285519028335492364104932938643519623279392563841070502618488592182415424460223111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124215671210468853635343225336503222725502094541382545856420548228629199673968514409329012739446609070689194936841658958277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2553113781328574079225 : Int) * (113043199241285589927099806847508918034680970961843151511259593566399076507890157956029243404772557 : Int) * (124215671210468853635343225336503222725502094541382545856420548228629199673968514409329012739446609070689194936841658958277 : Int) = (96204049956132682967648977846790312688113005209787957311428140373172236317998342658091796824523431045401521295607942775 : Int) * 1100365924784687546294521 * 338657355010628584285519028335492364104932938643519623279392563841070502618488592182415424460223111 := rfl
  have hBridge23 : ((q11EdgeS000G027082P02LogY ^ 2) * q11EdgeS000G027082P02LogH1) = N3.frac (96204049956132682967648977846790312688113005209787957311428140373172236317998342658091796824523431045401521295607942775) (124215671210468853635343225336503222725502094541382545856420548228629199673968514409329012739446609070689194936841658958277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124215671210468853635343225336503222725502094541382545856420548228629199673968514409329012739446609070689194936841658958277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (124215671210468853635343225336503222725502094541382545856420548228629199673968514409329012739446609070689194936841658958277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124215671210468853635343225336503222725502094541382545856420548228629199673968514409329012739446609070689194936841658958277 + (96204049956132682967648977846790312688113005209787957311428140373172236317998342658091796824523431045401521295607942775 : Int) * 1) * (124215671210468853635343225336503222725502094541382545856420548228629199673968514409329012739446609070689194936841658958277 : Int) = (124311875260424986318310874314350013038190207546592333813731976369002371910286512751987104536271132501734596458137266901052 : Int) * 1 * 124215671210468853635343225336503222725502094541382545856420548228629199673968514409329012739446609070689194936841658958277 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082P02LogY ^ 2) * q11EdgeS000G027082P02LogH1)) = N3.frac (124311875260424986318310874314350013038190207546592333813731976369002371910286512751987104536271132501734596458137266901052) (124215671210468853635343225336503222725502094541382545856420548228629199673968514409329012739446609070689194936841658958277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (124215671210468853635343225336503222725502094541382545856420548228629199673968514409329012739446609070689194936841658958277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124215671210468853635343225336503222725502094541382545856420548228629199673968514409329012739446609070689194936841658958277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (124311875260424986318310874314350013038190207546592333813731976369002371910286512751987104536271132501734596458137266901052 : Int) * 124215671210468853635343225336503222725502094541382545856420548228629199673968514409329012739446609070689194936841658958277 = (124311875260424986318310874314350013038190207546592333813731976369002371910286512751987104536271132501734596458137266901052 : Int) * 124215671210468853635343225336503222725502094541382545856420548228629199673968514409329012739446609070689194936841658958277 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082P02LogY ^ 2) * q11EdgeS000G027082P02LogH1)) = q11EdgeS000G027082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P02LogY ^ 2) 0 5 q11EdgeS000G027082P02LogH1 q11EdgeS000G027082P02LogH0 q11EdgeS000G027082P02LogH1_exact hBridge32
theorem q11EdgeS000G027082P02LogP0_exact : (q11EdgeS000G027082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G027082P02LogP0 := by
  have hBridge1 : q11EdgeS000G027082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G027082P02LogP1_exact : (q11EdgeS000G027082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G027082P02LogP1 := by
  have hBridge1 : q11EdgeS000G027082P02LogP1 = N3.frac (2553113781328574079225) (1100365924784687546294521) := rfl
  have hBridge2 : q11EdgeS000G027082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082P02LogY = N3.frac (-50528346315) (1048983281461) := rfl
  have hInt4 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50528346315 : Int) * (-50528346315 : Int) * (1100365924784687546294521 : Int) = (2553113781328574079225 : Int) * 1048983281461 * 1048983281461 := rfl
  have hBridge8 : (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) = N3.frac (2553113781328574079225) (1100365924784687546294521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P02LogY ^ 2) = (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) := pow_two q11EdgeS000G027082P02LogY
  have hBridge10 : (q11EdgeS000G027082P02LogY ^ 2) = N3.frac (2553113781328574079225) (1100365924784687546294521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2553113781328574079225 : Int) * (1100365924784687546294521 : Int) = (2553113781328574079225 : Int) * 1 * 1100365924784687546294521 := rfl
  have hBridge15 : (q11EdgeS000G027082P02LogP0 * (q11EdgeS000G027082P02LogY ^ 2)) = N3.frac (2553113781328574079225) (1100365924784687546294521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2553113781328574079225 : Int) * 1100365924784687546294521 = (2553113781328574079225 : Int) * 1100365924784687546294521 := rfl
  have hBridge19 : (q11EdgeS000G027082P02LogP0 * (q11EdgeS000G027082P02LogY ^ 2)) = q11EdgeS000G027082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P02LogY ^ 2) 0 q11EdgeS000G027082P02LogP0 q11EdgeS000G027082P02LogP1 q11EdgeS000G027082P02LogP0_exact hBridge19
theorem q11EdgeS000G027082P02LogP2_exact : (q11EdgeS000G027082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G027082P02LogP2 := by
  have hBridge1 : q11EdgeS000G027082P02LogP2 = N3.frac (6518389980409889980605427524988556576600625) (1210805168427260650475061297914524037557674619441) := rfl
  have hBridge2 : q11EdgeS000G027082P02LogP1 = N3.frac (2553113781328574079225) (1100365924784687546294521) := rfl
  have hBridge3 : q11EdgeS000G027082P02LogY = N3.frac (-50528346315) (1048983281461) := rfl
  have hInt4 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50528346315 : Int) * (-50528346315 : Int) * (1100365924784687546294521 : Int) = (2553113781328574079225 : Int) * 1048983281461 * 1048983281461 := rfl
  have hBridge8 : (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) = N3.frac (2553113781328574079225) (1100365924784687546294521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P02LogY ^ 2) = (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) := pow_two q11EdgeS000G027082P02LogY
  have hBridge10 : (q11EdgeS000G027082P02LogY ^ 2) = N3.frac (2553113781328574079225) (1100365924784687546294521) := hBridge9.trans hBridge8
  have hInt11 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1210805168427260650475061297914524037557674619441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2553113781328574079225 : Int) * (2553113781328574079225 : Int) * (1210805168427260650475061297914524037557674619441 : Int) = (6518389980409889980605427524988556576600625 : Int) * 1100365924784687546294521 * 1100365924784687546294521 := rfl
  have hBridge15 : (q11EdgeS000G027082P02LogP1 * (q11EdgeS000G027082P02LogY ^ 2)) = N3.frac (6518389980409889980605427524988556576600625) (1210805168427260650475061297914524037557674619441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1210805168427260650475061297914524037557674619441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1210805168427260650475061297914524037557674619441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6518389980409889980605427524988556576600625 : Int) * 1210805168427260650475061297914524037557674619441 = (6518389980409889980605427524988556576600625 : Int) * 1210805168427260650475061297914524037557674619441 := rfl
  have hBridge19 : (q11EdgeS000G027082P02LogP1 * (q11EdgeS000G027082P02LogY ^ 2)) = q11EdgeS000G027082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P02LogY ^ 2) 1 q11EdgeS000G027082P02LogP1 q11EdgeS000G027082P02LogP2 q11EdgeS000G027082P02LogP1_exact hBridge19
theorem q11EdgeS000G027082P02LogP3_exact : (q11EdgeS000G027082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G027082P02LogP3 := by
  have hBridge1 : q11EdgeS000G027082P02LogP3 = N3.frac (16642191291058584124020185125905987120077823476531493539934515625) (1332328748890542029102743252370359333706049649224771393145166068378382761) := rfl
  have hBridge2 : q11EdgeS000G027082P02LogP2 = N3.frac (6518389980409889980605427524988556576600625) (1210805168427260650475061297914524037557674619441) := rfl
  have hBridge3 : q11EdgeS000G027082P02LogY = N3.frac (-50528346315) (1048983281461) := rfl
  have hInt4 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50528346315 : Int) * (-50528346315 : Int) * (1100365924784687546294521 : Int) = (2553113781328574079225 : Int) * 1048983281461 * 1048983281461 := rfl
  have hBridge8 : (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) = N3.frac (2553113781328574079225) (1100365924784687546294521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P02LogY ^ 2) = (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) := pow_two q11EdgeS000G027082P02LogY
  have hBridge10 : (q11EdgeS000G027082P02LogY ^ 2) = N3.frac (2553113781328574079225) (1100365924784687546294521) := hBridge9.trans hBridge8
  have hInt11 : (1210805168427260650475061297914524037557674619441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1332328748890542029102743252370359333706049649224771393145166068378382761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6518389980409889980605427524988556576600625 : Int) * (2553113781328574079225 : Int) * (1332328748890542029102743252370359333706049649224771393145166068378382761 : Int) = (16642191291058584124020185125905987120077823476531493539934515625 : Int) * 1210805168427260650475061297914524037557674619441 * 1100365924784687546294521 := rfl
  have hBridge15 : (q11EdgeS000G027082P02LogP2 * (q11EdgeS000G027082P02LogY ^ 2)) = N3.frac (16642191291058584124020185125905987120077823476531493539934515625) (1332328748890542029102743252370359333706049649224771393145166068378382761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1332328748890542029102743252370359333706049649224771393145166068378382761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1332328748890542029102743252370359333706049649224771393145166068378382761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16642191291058584124020185125905987120077823476531493539934515625 : Int) * 1332328748890542029102743252370359333706049649224771393145166068378382761 = (16642191291058584124020185125905987120077823476531493539934515625 : Int) * 1332328748890542029102743252370359333706049649224771393145166068378382761 := rfl
  have hBridge19 : (q11EdgeS000G027082P02LogP2 * (q11EdgeS000G027082P02LogY ^ 2)) = q11EdgeS000G027082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P02LogY ^ 2) 2 q11EdgeS000G027082P02LogP2 q11EdgeS000G027082P02LogP3 q11EdgeS000G027082P02LogP2_exact hBridge19
theorem q11EdgeS000G027082P02LogP4_exact : (q11EdgeS000G027082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G027082P02LogP4 := by
  have hBridge1 : q11EdgeS000G027082P02LogP4 = N3.frac (42489407936708045885129636021203931359737793322312166596462709566345347363280750390625) (1466049155890167031539043412707759151969406660794457243633734042602036807872244987802664175152481) := rfl
  have hBridge2 : q11EdgeS000G027082P02LogP3 = N3.frac (16642191291058584124020185125905987120077823476531493539934515625) (1332328748890542029102743252370359333706049649224771393145166068378382761) := rfl
  have hBridge3 : q11EdgeS000G027082P02LogY = N3.frac (-50528346315) (1048983281461) := rfl
  have hInt4 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50528346315 : Int) * (-50528346315 : Int) * (1100365924784687546294521 : Int) = (2553113781328574079225 : Int) * 1048983281461 * 1048983281461 := rfl
  have hBridge8 : (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) = N3.frac (2553113781328574079225) (1100365924784687546294521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P02LogY ^ 2) = (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) := pow_two q11EdgeS000G027082P02LogY
  have hBridge10 : (q11EdgeS000G027082P02LogY ^ 2) = N3.frac (2553113781328574079225) (1100365924784687546294521) := hBridge9.trans hBridge8
  have hInt11 : (1332328748890542029102743252370359333706049649224771393145166068378382761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1466049155890167031539043412707759151969406660794457243633734042602036807872244987802664175152481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16642191291058584124020185125905987120077823476531493539934515625 : Int) * (2553113781328574079225 : Int) * (1466049155890167031539043412707759151969406660794457243633734042602036807872244987802664175152481 : Int) = (42489407936708045885129636021203931359737793322312166596462709566345347363280750390625 : Int) * 1332328748890542029102743252370359333706049649224771393145166068378382761 * 1100365924784687546294521 := rfl
  have hBridge15 : (q11EdgeS000G027082P02LogP3 * (q11EdgeS000G027082P02LogY ^ 2)) = N3.frac (42489407936708045885129636021203931359737793322312166596462709566345347363280750390625) (1466049155890167031539043412707759151969406660794457243633734042602036807872244987802664175152481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1466049155890167031539043412707759151969406660794457243633734042602036807872244987802664175152481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1466049155890167031539043412707759151969406660794457243633734042602036807872244987802664175152481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42489407936708045885129636021203931359737793322312166596462709566345347363280750390625 : Int) * 1466049155890167031539043412707759151969406660794457243633734042602036807872244987802664175152481 = (42489407936708045885129636021203931359737793322312166596462709566345347363280750390625 : Int) * 1466049155890167031539043412707759151969406660794457243633734042602036807872244987802664175152481 := rfl
  have hBridge19 : (q11EdgeS000G027082P02LogP3 * (q11EdgeS000G027082P02LogY ^ 2)) = q11EdgeS000G027082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P02LogY ^ 2) 3 q11EdgeS000G027082P02LogP3 q11EdgeS000G027082P02LogP4 q11EdgeS000G027082P02LogP3_exact hBridge19
theorem q11EdgeS000G027082P02LogP5_exact : (q11EdgeS000G027082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G027082P02LogP5 := by
  have hBridge1 : q11EdgeS000G027082P02LogP5 = N3.frac (108480292963701005812524069951605285641351103000200914999708883433884377096234618752578574837891668447265625) (1613190535200894203056405523850691204227299929108864231901565561410768826934656031289987178434371546372586947231709856601) := rfl
  have hBridge2 : q11EdgeS000G027082P02LogP4 = N3.frac (42489407936708045885129636021203931359737793322312166596462709566345347363280750390625) (1466049155890167031539043412707759151969406660794457243633734042602036807872244987802664175152481) := rfl
  have hBridge3 : q11EdgeS000G027082P02LogY = N3.frac (-50528346315) (1048983281461) := rfl
  have hInt4 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50528346315 : Int) * (-50528346315 : Int) * (1100365924784687546294521 : Int) = (2553113781328574079225 : Int) * 1048983281461 * 1048983281461 := rfl
  have hBridge8 : (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) = N3.frac (2553113781328574079225) (1100365924784687546294521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P02LogY ^ 2) = (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) := pow_two q11EdgeS000G027082P02LogY
  have hBridge10 : (q11EdgeS000G027082P02LogY ^ 2) = N3.frac (2553113781328574079225) (1100365924784687546294521) := hBridge9.trans hBridge8
  have hInt11 : (1466049155890167031539043412707759151969406660794457243633734042602036807872244987802664175152481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1613190535200894203056405523850691204227299929108864231901565561410768826934656031289987178434371546372586947231709856601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42489407936708045885129636021203931359737793322312166596462709566345347363280750390625 : Int) * (2553113781328574079225 : Int) * (1613190535200894203056405523850691204227299929108864231901565561410768826934656031289987178434371546372586947231709856601 : Int) = (108480292963701005812524069951605285641351103000200914999708883433884377096234618752578574837891668447265625 : Int) * 1466049155890167031539043412707759151969406660794457243633734042602036807872244987802664175152481 * 1100365924784687546294521 := rfl
  have hBridge15 : (q11EdgeS000G027082P02LogP4 * (q11EdgeS000G027082P02LogY ^ 2)) = N3.frac (108480292963701005812524069951605285641351103000200914999708883433884377096234618752578574837891668447265625) (1613190535200894203056405523850691204227299929108864231901565561410768826934656031289987178434371546372586947231709856601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1613190535200894203056405523850691204227299929108864231901565561410768826934656031289987178434371546372586947231709856601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1613190535200894203056405523850691204227299929108864231901565561410768826934656031289987178434371546372586947231709856601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108480292963701005812524069951605285641351103000200914999708883433884377096234618752578574837891668447265625 : Int) * 1613190535200894203056405523850691204227299929108864231901565561410768826934656031289987178434371546372586947231709856601 = (108480292963701005812524069951605285641351103000200914999708883433884377096234618752578574837891668447265625 : Int) * 1613190535200894203056405523850691204227299929108864231901565561410768826934656031289987178434371546372586947231709856601 := rfl
  have hBridge19 : (q11EdgeS000G027082P02LogP4 * (q11EdgeS000G027082P02LogY ^ 2)) = q11EdgeS000G027082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P02LogY ^ 2) 4 q11EdgeS000G027082P02LogP4 q11EdgeS000G027082P02LogP5 q11EdgeS000G027082P02LogP4_exact hBridge19
theorem q11EdgeS000G027082P02LogP6_exact : (q11EdgeS000G027082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G027082P02LogP6 := by
  have hBridge1 : q11EdgeS000G027082P02LogP6 = N3.frac (276962530968186183078122609720707927100873121569613454107795511919204643042338783715997357775158483019619747555437413203369140625) (1775099895120236998144740067190528976647864555257944118865553709427425580185758350985494642770751202392269929015959653962749445369881009821983121) := rfl
  have hBridge2 : q11EdgeS000G027082P02LogP5 = N3.frac (108480292963701005812524069951605285641351103000200914999708883433884377096234618752578574837891668447265625) (1613190535200894203056405523850691204227299929108864231901565561410768826934656031289987178434371546372586947231709856601) := rfl
  have hBridge3 : q11EdgeS000G027082P02LogY = N3.frac (-50528346315) (1048983281461) := rfl
  have hInt4 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50528346315 : Int) * (-50528346315 : Int) * (1100365924784687546294521 : Int) = (2553113781328574079225 : Int) * 1048983281461 * 1048983281461 := rfl
  have hBridge8 : (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) = N3.frac (2553113781328574079225) (1100365924784687546294521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P02LogY ^ 2) = (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) := pow_two q11EdgeS000G027082P02LogY
  have hBridge10 : (q11EdgeS000G027082P02LogY ^ 2) = N3.frac (2553113781328574079225) (1100365924784687546294521) := hBridge9.trans hBridge8
  have hInt11 : (1613190535200894203056405523850691204227299929108864231901565561410768826934656031289987178434371546372586947231709856601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1775099895120236998144740067190528976647864555257944118865553709427425580185758350985494642770751202392269929015959653962749445369881009821983121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108480292963701005812524069951605285641351103000200914999708883433884377096234618752578574837891668447265625 : Int) * (2553113781328574079225 : Int) * (1775099895120236998144740067190528976647864555257944118865553709427425580185758350985494642770751202392269929015959653962749445369881009821983121 : Int) = (276962530968186183078122609720707927100873121569613454107795511919204643042338783715997357775158483019619747555437413203369140625 : Int) * 1613190535200894203056405523850691204227299929108864231901565561410768826934656031289987178434371546372586947231709856601 * 1100365924784687546294521 := rfl
  have hBridge15 : (q11EdgeS000G027082P02LogP5 * (q11EdgeS000G027082P02LogY ^ 2)) = N3.frac (276962530968186183078122609720707927100873121569613454107795511919204643042338783715997357775158483019619747555437413203369140625) (1775099895120236998144740067190528976647864555257944118865553709427425580185758350985494642770751202392269929015959653962749445369881009821983121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1775099895120236998144740067190528976647864555257944118865553709427425580185758350985494642770751202392269929015959653962749445369881009821983121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1775099895120236998144740067190528976647864555257944118865553709427425580185758350985494642770751202392269929015959653962749445369881009821983121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (276962530968186183078122609720707927100873121569613454107795511919204643042338783715997357775158483019619747555437413203369140625 : Int) * 1775099895120236998144740067190528976647864555257944118865553709427425580185758350985494642770751202392269929015959653962749445369881009821983121 = (276962530968186183078122609720707927100873121569613454107795511919204643042338783715997357775158483019619747555437413203369140625 : Int) * 1775099895120236998144740067190528976647864555257944118865553709427425580185758350985494642770751202392269929015959653962749445369881009821983121 := rfl
  have hBridge19 : (q11EdgeS000G027082P02LogP5 * (q11EdgeS000G027082P02LogY ^ 2)) = q11EdgeS000G027082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P02LogY ^ 2) 5 q11EdgeS000G027082P02LogP5 q11EdgeS000G027082P02LogP6 q11EdgeS000G027082P02LogP5_exact hBridge19
def q11EdgeS000G027082P02LogPositive : QI := ⟨((1418240251909 : Rat) / 1099511627776), ((1418240251911 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G027082P02LogPositive_exact : logPos q11EdgeS000G027082P02LogArgument q11EdgeS000G027082P02LogK = q11EdgeS000G027082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G027082P02LogArgument q11EdgeS000G027082P02LogK q11EdgeS000G027082P02LogDown q11EdgeS000G027082P02LogUp q11EdgeS000G027082P02LogY q11EdgeS000G027082P02LogH0 q11EdgeS000G027082P02LogP6 q11EdgeS000G027082P02LogPositive
    q11EdgeS000G027082P02LogDown_exact q11EdgeS000G027082P02LogUp_exact q11EdgeS000G027082P02LogY_exact q11EdgeS000G027082P02LogH0_exact q11EdgeS000G027082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P02LogDown = N3.frac (499227467573) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G027082P02LogUp = N3.frac (998454935147) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G027082P02LogY = N3.frac (-50528346315) (1048983281461) := rfl
  have hBridge7 : q11EdgeS000G027082P02LogH0 = N3.frac (124311875260424986318310874314350013038190207546592333813731976369002371910286512751987104536271132501734596458137266901052) (124215671210468853635343225336503222725502094541382545856420548228629199673968514409329012739446609070689194936841658958277) := rfl
  have hBridge8 : q11EdgeS000G027082P02LogP6 = N3.frac (276962530968186183078122609720707927100873121569613454107795511919204643042338783715997357775158483019619747555437413203369140625) (1775099895120236998144740067190528976647864555257944118865553709427425580185758350985494642770751202392269929015959653962749445369881009821983121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (499227467573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499227467572 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G027082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1048983281461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048983281460 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50528346315 : Int) * 1 < (0 : Int) * 1048983281461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50528346314 rfl
  have hBridge16 : q11EdgeS000G027082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G027082P02LogY) = N3.frac (50528346315) (1048983281461) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50528346315) (1048983281461))
  have hInt18 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (124215671210468853635343225336503222725502094541382545856420548228629199673968514409329012739446609070689194936841658958277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130300162395238284062737255600500706521798935180848118812178335236496068739801683585493209934616176980180799417684470057420454346602697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50528346315 : Int) * (124311875260424986318310874314350013038190207546592333813731976369002371910286512751987104536271132501734596458137266901052 : Int) * (130300162395238284062737255600500706521798935180848118812178335236496068739801683585493209934616176980180799417684470057420454346602697 : Int) = (-6281273484225834522770748683185915632918440127755943941064334004562348078939385027206068122422815261784898028053532221783942293823380 : Int) * 1048983281461 * 124215671210468853635343225336503222725502094541382545856420548228629199673968514409329012739446609070689194936841658958277 := rfl
  have hBridge22 : (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogH0) = N3.frac (-6281273484225834522770748683185915632918440127755943941064334004562348078939385027206068122422815261784898028053532221783942293823380) (130300162395238284062737255600500706521798935180848118812178335236496068739801683585493209934616176980180799417684470057420454346602697) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (130300162395238284062737255600500706521798935180848118812178335236496068739801683585493209934616176980180799417684470057420454346602697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130300162395238284062737255600500706521798935180848118812178335236496068739801683585493209934616176980180799417684470057420454346602697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6281273484225834522770748683185915632918440127755943941064334004562348078939385027206068122422815261784898028053532221783942293823380 : Int) * (130300162395238284062737255600500706521798935180848118812178335236496068739801683585493209934616176980180799417684470057420454346602697 : Int) = (-12562546968451669045541497366371831265836880255511887882128668009124696157878770054412136244845630523569796056107064443567884587646760 : Int) * 1 * 130300162395238284062737255600500706521798935180848118812178335236496068739801683585493209934616176980180799417684470057420454346602697 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogH0)) = N3.frac (-12562546968451669045541497366371831265836880255511887882128668009124696157878770054412136244845630523569796056107064443567884587646760) (130300162395238284062737255600500706521798935180848118812178335236496068739801683585493209934616176980180799417684470057420454346602697) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1775099895120236998144740067190528976647864555257944118865553709427425580185758350985494642770751202392269929015959653962749445369881009821983121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1862050112904303147461889604718406709024483201052749583096154766793921776532628576955548353585898557437454663479634896453826965461855534578172225721134219781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50528346315 : Int) * (276962530968186183078122609720707927100873121569613454107795511919204643042338783715997357775158483019619747555437413203369140625 : Int) * (1862050112904303147461889604718406709024483201052749583096154766793921776532628576955548353585898557437454663479634896453826965461855534578172225721134219781 : Int) = (13994458681039423705969371923999515567518691025544524989842050967456282502999249271157797099288165734025393544094016275647589462283935546875 : Int) * 1048983281461 * 1775099895120236998144740067190528976647864555257944118865553709427425580185758350985494642770751202392269929015959653962749445369881009821983121 := rfl
  have hBridge32 : ((-q11EdgeS000G027082P02LogY) * q11EdgeS000G027082P02LogP6) = N3.frac (13994458681039423705969371923999515567518691025544524989842050967456282502999249271157797099288165734025393544094016275647589462283935546875) (1862050112904303147461889604718406709024483201052749583096154766793921776532628576955548353585898557437454663479634896453826965461855534578172225721134219781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1048983281461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50528346315 : Int) * (-50528346315 : Int) * (1100365924784687546294521 : Int) = (2553113781328574079225 : Int) * 1048983281461 * 1048983281461 := rfl
  have hBridge37 : (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) = N3.frac (2553113781328574079225) (1100365924784687546294521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G027082P02LogY ^ 2) = (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogY) := pow_two q11EdgeS000G027082P02LogY
  have hBridge39 : (q11EdgeS000G027082P02LogY ^ 2) = N3.frac (2553113781328574079225) (1100365924784687546294521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1100365924784687546294521 - (2553113781328574079225 : Int) * 1) * (1100365924784687546294521 : Int) = (1097812811003358972215296 : Int) * 1 * 1100365924784687546294521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G027082P02LogY ^ 2)) = N3.frac (1097812811003358972215296) (1100365924784687546294521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1862050112904303147461889604718406709024483201052749583096154766793921776532628576955548353585898557437454663479634896453826965461855534578172225721134219781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1100365924784687546294521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1857729708484554652816418818412352934086651000631766322097129695523594232318748887994890732153960857458034005094311006286866288653617979968976336277320237056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1097812811003358972215296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13994458681039423705969371923999515567518691025544524989842050967456282502999249271157797099288165734025393544094016275647589462283935546875 : Int) * 1100365924784687546294521 * (1857729708484554652816418818412352934086651000631766322097129695523594232318748887994890732153960857458034005094311006286866288653617979968976336277320237056 : Int) = (13994458681039423705969371923999515567518691025544524989842050967456282502999249271157797099288165734025393544094016275647589462283935546875 : Int) * 1862050112904303147461889604718406709024483201052749583096154766793921776532628576955548353585898557437454663479634896453826965461855534578172225721134219781 * (1097812811003358972215296 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G027082P02LogY) * q11EdgeS000G027082P02LogP6) / ((1 : Rat) - (q11EdgeS000G027082P02LogY ^ 2))) = N3.frac (13994458681039423705969371923999515567518691025544524989842050967456282502999249271157797099288165734025393544094016275647589462283935546875) (1857729708484554652816418818412352934086651000631766322097129695523594232318748887994890732153960857458034005094311006286866288653617979968976336277320237056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1857729708484554652816418818412352934086651000631766322097129695523594232318748887994890732153960857458034005094311006286866288653617979968976336277320237056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (928864854242277326408209409206176467043325500315883161048564847761797116159374443997445366076980428729017002547155503143433144326808989984488168138660118528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13994458681039423705969371923999515567518691025544524989842050967456282502999249271157797099288165734025393544094016275647589462283935546875 : Int) * (928864854242277326408209409206176467043325500315883161048564847761797116159374443997445366076980428729017002547155503143433144326808989984488168138660118528 : Int) = (13994458681039423705969371923999515567518691025544524989842050967456282502999249271157797099288165734025393544094016275647589462283935546875 : Int) * 1 * 1857729708484554652816418818412352934086651000631766322097129695523594232318748887994890732153960857458034005094311006286866288653617979968976336277320237056 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G027082P02LogY) * q11EdgeS000G027082P02LogP6) / ((1 : Rat) - (q11EdgeS000G027082P02LogY ^ 2)))) = N3.frac (13994458681039423705969371923999515567518691025544524989842050967456282502999249271157797099288165734025393544094016275647589462283935546875) (928864854242277326408209409206176467043325500315883161048564847761797116159374443997445366076980428729017002547155503143433144326808989984488168138660118528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G027082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G027082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G027082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G027082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((998454935147 : Int) * 549755813888 - (499227467573 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G027082P02LogUp - q11EdgeS000G027082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998454935146 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (499227467573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (998454935146 : Int) = (1 : Int) * 1099511627776 * (499227467573 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G027082P02LogUp - q11EdgeS000G027082P02LogDown) / q11EdgeS000G027082P02LogDown) = N3.frac (1) (998454935146) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (130300162395238284062737255600500706521798935180848118812178335236496068739801683585493209934616176980180799417684470057420454346602697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (928864854242277326408209409206176467043325500315883161048564847761797116159374443997445366076980428729017002547155503143433144326808989984488168138660118528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (71522593776655354133432124508875587962336063524323003400739493277658377944271832187803293187927493012134309196130973742044352113164292228805588946676829126656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-12562546968451669045541497366371831265836880255511887882128668009124696157878770054412136244845630523569796056107064443567884587646760 : Int) * 928864854242277326408209409206176467043325500315883161048564847761797116159374443997445366076980428729017002547155503143433144326808989984488168138660118528 - (13994458681039423705969371923999515567518691025544524989842050967456282502999249271157797099288165734025393544094016275647589462283935546875 : Int) * 130300162395238284062737255600500706521798935180848118812178335236496068739801683585493209934616176980180799417684470057420454346602697) * (71522593776655354133432124508875587962336063524323003400739493277658377944271832187803293187927493012134309196130973742044352113164292228805588946676829126656 : Int) = (-6895662500398827256947307636397009412884984508250180849615080936596850841994180322759824328683615092094824877825217163931336454565169285621332742319395529855 : Int) * 130300162395238284062737255600500706521798935180848118812178335236496068739801683585493209934616176980180799417684470057420454346602697 * 928864854242277326408209409206176467043325500315883161048564847761797116159374443997445366076980428729017002547155503143433144326808989984488168138660118528 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P02LogY) * q11EdgeS000G027082P02LogP6) / ((1 : Rat) - (q11EdgeS000G027082P02LogY ^ 2))))) = N3.frac (-6895662500398827256947307636397009412884984508250180849615080936596850841994180322759824328683615092094824877825217163931336454565169285621332742319395529855) (71522593776655354133432124508875587962336063524323003400739493277658377944271832187803293187927493012134309196130973742044352113164292228805588946676829126656) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G027082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (71522593776655354133432124508875587962336063524323003400739493277658377944271832187803293187927493012134309196130973742044352113164292228805588946676829126656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (34104630363776852671352445845067781430404693376695157719011065138653935405860820859815260499919649606768755529466139670393158012945314516451639626825728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6895662500398827256947307636397009412884984508250180849615080936596850841994180322759824328683615092094824877825217163931336454565169285621332742319395529855 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 71522593776655354133432124508875587962336063524323003400739493277658377944271832187803293187927493012134309196130973742044352113164292228805588946676829126656) * (34104630363776852671352445845067781430404693376695157719011065138653935405860820859815260499919649606768755529466139670393158012945314516451639626825728000000000000000000000 : Int) = (43990948650764022658912513607169966624052721647632912086305867058198218407077159313446798668613776528767412343286794544578102594500362852501792704089041498796311787900764277 : Int) * 71522593776655354133432124508875587962336063524323003400739493277658377944271832187803293187927493012134309196130973742044352113164292228805588946676829126656 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P02LogY) * q11EdgeS000G027082P02LogP6) / ((1 : Rat) - (q11EdgeS000G027082P02LogY ^ 2))))) + ((q11EdgeS000G027082P02LogK : Rat) * L2.lo)) = N3.frac (43990948650764022658912513607169966624052721647632912086305867058198218407077159313446798668613776528767412343286794544578102594500362852501792704089041498796311787900764277) (34104630363776852671352445845067781430404693376695157719011065138653935405860820859815260499919649606768755529466139670393158012945314516451639626825728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (130300162395238284062737255600500706521798935180848118812178335236496068739801683585493209934616176980180799417684470057420454346602697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (928864854242277326408209409206176467043325500315883161048564847761797116159374443997445366076980428729017002547155503143433144326808989984488168138660118528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (71522593776655354133432124508875587962336063524323003400739493277658377944271832187803293187927493012134309196130973742044352113164292228805588946676829126656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-12562546968451669045541497366371831265836880255511887882128668009124696157878770054412136244845630523569796056107064443567884587646760 : Int) * 928864854242277326408209409206176467043325500315883161048564847761797116159374443997445366076980428729017002547155503143433144326808989984488168138660118528 + (13994458681039423705969371923999515567518691025544524989842050967456282502999249271157797099288165734025393544094016275647589462283935546875 : Int) * 130300162395238284062737255600500706521798935180848118812178335236496068739801683585493209934616176980180799417684470057420454346602697) * (71522593776655354133432124508875587962336063524323003400739493277658377944271832187803293187927493012134309196130973742044352113164292228805588946676829126656 : Int) = (-6895662500398825101800670756325758693601708212324783451736663002740002406318331334492318866799227333794071587447694124020730664086662835892555550593321311105 : Int) * 130300162395238284062737255600500706521798935180848118812178335236496068739801683585493209934616176980180799417684470057420454346602697 * 928864854242277326408209409206176467043325500315883161048564847761797116159374443997445366076980428729017002547155503143433144326808989984488168138660118528 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P02LogY) * q11EdgeS000G027082P02LogP6) / ((1 : Rat) - (q11EdgeS000G027082P02LogY ^ 2))))) = N3.frac (-6895662500398825101800670756325758693601708212324783451736663002740002406318331334492318866799227333794071587447694124020730664086662835892555550593321311105) (71522593776655354133432124508875587962336063524323003400739493277658377944271832187803293187927493012134309196130973742044352113164292228805588946676829126656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (71522593776655354133432124508875587962336063524323003400739493277658377944271832187803293187927493012134309196130973742044352113164292228805588946676829126656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998454935146 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (71522593776655354133432124508875587962336063524323003400739493277658377944271832187803293187927493012134309196130973742044352113164292228805588946676829126656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6895662500398825101800670756325758693601708212324783451736663002740002406318331334492318866799227333794071587447694124020730664086662835892555550593321311105 : Int) * 998454935146 + (1 : Int) * 71522593776655354133432124508875587962336063524323003400739493277658377944271832187803293187927493012134309196130973742044352113164292228805588946676829126656) * (71522593776655354133432124508875587962336063524323003400739493277658377944271832187803293187927493012134309196130973742044352113164292228805588946676829126656 : Int) = (-6895662500327191829973337961935152034395955460230572848512424088712299581824190529260956797739971864136569023807063778591471061789867687919420237656310455169 : Int) * 71522593776655354133432124508875587962336063524323003400739493277658377944271832187803293187927493012134309196130973742044352113164292228805588946676829126656 * 998454935146 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P02LogY) * q11EdgeS000G027082P02LogP6) / ((1 : Rat) - (q11EdgeS000G027082P02LogY ^ 2))))) + ((q11EdgeS000G027082P02LogUp - q11EdgeS000G027082P02LogDown) / q11EdgeS000G027082P02LogDown)) = N3.frac (-6895662500327191829973337961935152034395955460230572848512424088712299581824190529260956797739971864136569023807063778591471061789867687919420237656310455169) (71522593776655354133432124508875587962336063524323003400739493277658377944271832187803293187927493012134309196130973742044352113164292228805588946676829126656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G027082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (71522593776655354133432124508875587962336063524323003400739493277658377944271832187803293187927493012134309196130973742044352113164292228805588946676829126656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (34104630363776852671352445845067781430404693376695157719011065138653935405860820859815260499919649606768755529466139670393158012945314516451639626825728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6895662500327191829973337961935152034395955460230572848512424088712299581824190529260956797739971864136569023807063778591471061789867687919420237656310455169 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 71522593776655354133432124508875587962336063524323003400739493277658377944271832187803293187927493012134309196130973742044352113164292228805588946676829126656) * (34104630363776852671352445845067781430404693376695157719011065138653935405860820859815260499919649606768755529466139670393158012945314516451639626825728000000000000000000000 : Int) = (43990948650798181092405658053550185171280530264765747082065511077770093629746507448467142585903599532695531259032533704812617789949983836191101447036340339864394205338009483 : Int) * 71522593776655354133432124508875587962336063524323003400739493277658377944271832187803293187927493012134309196130973742044352113164292228805588946676829126656 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P02LogY) * q11EdgeS000G027082P02LogP6) / ((1 : Rat) - (q11EdgeS000G027082P02LogY ^ 2))))) + ((q11EdgeS000G027082P02LogUp - q11EdgeS000G027082P02LogDown) / q11EdgeS000G027082P02LogDown)) + ((q11EdgeS000G027082P02LogK : Rat) * L2.hi)) = N3.frac (43990948650798181092405658053550185171280530264765747082065511077770093629746507448467142585903599532695531259032533704812617789949983836191101447036340339864394205338009483) (34104630363776852671352445845067781430404693376695157719011065138653935405860820859815260499919649606768755529466139670393158012945314516451639626825728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (34104630363776852671352445845067781430404693376695157719011065138653935405860820859815260499919649606768755529466139670393158012945314516451639626825728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418240251909 : Int) * 34104630363776852671352445845067781430404693376695157719011065138653935405860820859815260499919649606768755529466139670393158012945314516451639626825728000000000000000000000 ≤ (43990948650764022658912513607169966624052721647632912086305867058198218407077159313446798668613776528767412343286794544578102594500362852501792704089041498796311787900764277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25767658476573087162988706474894726451851552014529227175614283246308503940051182695181900041027802850163377290175529495018082523280780865655476822832766579986192158741757952 rfl
  have hInt115 : (43990948650764022658912513607169966624052721647632912086305867058198218407077159313446798668613776528767412343286794544578102594500362852501792704089041498796311787900764277 : Int) * 1099511627776 < ((1418240251909 : Int)+1) * 34104630363776852671352445845067781430404693376695157719011065138653935405860820859815260499919649606768755529466139670393158012945314516451639626825728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8336971887203765508363739370173054978553141362165930543396781892345431465809638164633360458891846756605378239290610175375075489664533650796162803992961420013807841258242047 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P02LogY) * q11EdgeS000G027082P02LogP6) / ((1 : Rat) - (q11EdgeS000G027082P02LogY ^ 2))))) + ((q11EdgeS000G027082P02LogK : Rat) * L2.lo))) = N3.frac (1418240251909) 1099511627776 := root129_rdn_cert (1418240251909 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (34104630363776852671352445845067781430404693376695157719011065138653935405860820859815260499919649606768755529466139670393158012945314516451639626825728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418240251911 : Int)-1) * 34104630363776852671352445845067781430404693376695157719011065138653935405860820859815260499919649606768755529466139670393158012945314516451639626825728000000000000000000000 < (43990948650798181092405658053550185171280530264765747082065511077770093629746507448467142585903599532695531259032533704812617789949983836191101447036340339864394205338009483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29220622925121722467844706498900729938569826843138323066379346813591992291238533210040240949044224392688482766468482271644480488813668155416745721092655815336794937054199807 rfl
  have hInt119 : (43990948650798181092405658053550185171280530264765747082065511077770093629746507448467142585903599532695531259032533704812617789949983836191101447036340339864394205338009483 : Int) * 1099511627776 ≤ (1418240251911 : Int) * 34104630363776852671352445845067781430404693376695157719011065138653935405860820859815260499919649606768755529466139670393158012945314516451639626825728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4884007438655130203507739346167051491834866533556834652631718325061943114622287649775019550875425214080272762997657398748677524131646361034893905733072184663205062945800192 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P02LogY) * q11EdgeS000G027082P02LogP6) / ((1 : Rat) - (q11EdgeS000G027082P02LogY ^ 2))))) + ((q11EdgeS000G027082P02LogUp - q11EdgeS000G027082P02LogDown) / q11EdgeS000G027082P02LogDown)) + ((q11EdgeS000G027082P02LogK : Rat) * L2.hi))) = N3.frac (1418240251911) 1099511627776 := root129_rup_cert (1418240251911 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G027082P02LogPositive.lo = N3.frac (1418240251909) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G027082P02LogPositive.hi = N3.frac (1418240251911) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418240251909 : Int) * 1099511627776 = (1418240251909 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P02LogY) * q11EdgeS000G027082P02LogP6) / ((1 : Rat) - (q11EdgeS000G027082P02LogY ^ 2))))) + ((q11EdgeS000G027082P02LogK : Rat) * L2.lo))) = q11EdgeS000G027082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418240251911 : Int) * 1099511627776 = (1418240251911 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G027082P02LogY * q11EdgeS000G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P02LogY) * q11EdgeS000G027082P02LogP6) / ((1 : Rat) - (q11EdgeS000G027082P02LogY ^ 2))))) + ((q11EdgeS000G027082P02LogUp - q11EdgeS000G027082P02LogDown) / q11EdgeS000G027082P02LogDown)) + ((q11EdgeS000G027082P02LogK : Rat) * L2.hi))) = q11EdgeS000G027082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G027082P02LogValue : QI := ⟨((1418240251909 : Rat) / 1099511627776), ((1418240251911 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G027082P02LogValue_exact : logI q11EdgeS000G027082P02LogArgument = q11EdgeS000G027082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G027082P02LogArgument q11EdgeS000G027082P02LogK q11EdgeS000G027082P02LogPositive q11EdgeS000G027082P02LogValue q11EdgeS000G027082P02LogK_exact q11EdgeS000G027082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P02LogArgument = N3.frac (355038234008843556365184448985936919753961) (97743186211170453044118890673624025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97743186211170453044118890673624025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97743186211170453044118890673624024999999 rfl
  have hInt7 : (0 : Int) * 97743186211170453044118890673624025000000 < (355038234008843556365184448985936919753961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 355038234008843556365184448985936919753960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G027082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082P02LogPositive.lo = N3.frac (1418240251909) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G027082P02LogPositive.hi = N3.frac (1418240251911) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G027082P02LogValue.lo = N3.frac (1418240251909) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G027082P02LogValue.hi = N3.frac (1418240251911) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1418240251909 : Int) * 1099511627776 = (1418240251909 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G027082P02LogPositive.lo = q11EdgeS000G027082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1418240251911 : Int) * 1099511627776 = (1418240251911 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G027082P02LogPositive.hi = q11EdgeS000G027082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G027082P02AtanMagnitude : Rat := ((595659578640197943469 : Rat) / 15096369862500000000)
def q11EdgeS000G027082P02AtanReduced : Rat := ((15096369862500000000 : Rat) / 595659578640197943469)
def q11EdgeS000G027082P02AtanRatio : Rat := ((15096369862500000000 : Rat) / 595659578640197943469)
def q11EdgeS000G027082P02AtanDown : Rat := ((27865973781 : Rat) / 1099511627776)
def q11EdgeS000G027082P02AtanUp : Rat := ((13932986891 : Rat) / 549755813888)
def q11EdgeS000G027082P02AtanIndex : Nat := 0
theorem q11EdgeS000G027082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G027082P02AtanArgument = q11EdgeS000G027082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G027082P02AtanArgument = N3.frac (595659578640197943469) (15096369862500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt5 : (0 : Int) * 15096369862500000000 ≤ (595659578640197943469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595659578640197943469 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G027082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G027082P02AtanMagnitude = N3.frac (595659578640197943469) (15096369862500000000) := rfl
  have hInt8 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (595659578640197943469 : Int) * 15096369862500000000 = (595659578640197943469 : Int) * 15096369862500000000 := rfl
  have hBridge11 : q11EdgeS000G027082P02AtanArgument = q11EdgeS000G027082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G027082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G027082P02AtanMagnitude = q11EdgeS000G027082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G027082P02AtanMagnitude = N3.frac (595659578640197943469) (15096369862500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt5 : (1 : Int) * 15096369862500000000 < (595659578640197943469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 580563208777697943468 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G027082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (595659578640197943469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (595659578640197943469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15096369862500000000 * (595659578640197943469 : Int) = (15096369862500000000 : Int) * 1 * (595659578640197943469 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G027082P02AtanMagnitude) = N3.frac (15096369862500000000) (595659578640197943469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G027082P02AtanReduced = N3.frac (15096369862500000000) (595659578640197943469) := rfl
  have hInt14 : (595659578640197943469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (595659578640197943469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15096369862500000000 : Int) * 595659578640197943469 = (15096369862500000000 : Int) * 595659578640197943469 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G027082P02AtanMagnitude) = q11EdgeS000G027082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G027082P02AtanIndex_exact : atIdx q11EdgeS000G027082P02AtanReduced = q11EdgeS000G027082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G027082P02AtanReduced = N3.frac (15096369862500000000) (595659578640197943469) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (595659578640197943469 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595659578640197943468 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (15096369862500000000 : Int) * 8 < (1 : Int) * 595659578640197943469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 474888619740197943468 rfl
  have hBridge13 : q11EdgeS000G027082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G027082P02AtanIndex]
theorem q11EdgeS000G027082P02AtanRatio_exact : (q11EdgeS000G027082P02AtanReduced - (q11EdgeS000G027082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G027082P02AtanReduced * ((q11EdgeS000G027082P02AtanIndex : Rat) / 4)) = q11EdgeS000G027082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G027082P02AtanReduced = N3.frac (15096369862500000000) (595659578640197943469) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G027082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G027082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G027082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G027082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (595659578640197943469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (595659578640197943469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15096369862500000000 : Int) * 1 - (0 : Int) * 595659578640197943469) * (595659578640197943469 : Int) = (15096369862500000000 : Int) * 595659578640197943469 * 1 := rfl
  have hBridge16 : (q11EdgeS000G027082P02AtanReduced - ((q11EdgeS000G027082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (15096369862500000000) (595659578640197943469) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (595659578640197943469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15096369862500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 595659578640197943469 * 1 := rfl
  have hBridge22 : (q11EdgeS000G027082P02AtanReduced * ((q11EdgeS000G027082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G027082P02AtanReduced * ((q11EdgeS000G027082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (595659578640197943469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (595659578640197943469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (15096369862500000000 : Int) * 1 * (595659578640197943469 : Int) = (15096369862500000000 : Int) * 595659578640197943469 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082P02AtanReduced - ((q11EdgeS000G027082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082P02AtanReduced * ((q11EdgeS000G027082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (15096369862500000000) (595659578640197943469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G027082P02AtanRatio = N3.frac (15096369862500000000) (595659578640197943469) := rfl
  have hInt35 : (595659578640197943469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (595659578640197943469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (15096369862500000000 : Int) * 595659578640197943469 = (15096369862500000000 : Int) * 595659578640197943469 := rfl
  have hBridge38 : ((q11EdgeS000G027082P02AtanReduced - ((q11EdgeS000G027082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082P02AtanReduced * ((q11EdgeS000G027082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G027082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G027082P02AtanDown_exact : rdn q11EdgeS000G027082P02AtanRatio = q11EdgeS000G027082P02AtanDown := by
  have hBridge1 : q11EdgeS000G027082P02AtanRatio = N3.frac (15096369862500000000) (595659578640197943469) := rfl
  have hInt2 : 0 < (595659578640197943469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27865973781 : Int) * 595659578640197943469 ≤ (15096369862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236660775442725813711 rfl
  have hInt4 : (15096369862500000000 : Int) * 1099511627776 < ((27865973781 : Int)+1) * 595659578640197943469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358998803197472129757 rfl
  have hBridge5 : (rdn q11EdgeS000G027082P02AtanRatio) = N3.frac (27865973781) 1099511627776 := root129_rdn_cert (27865973781 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082P02AtanDown = N3.frac (27865973781) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27865973781 : Int) * 1099511627776 = (27865973781 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G027082P02AtanRatio) = q11EdgeS000G027082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G027082P02AtanUp_exact : rup q11EdgeS000G027082P02AtanRatio = q11EdgeS000G027082P02AtanUp := by
  have hBridge1 : q11EdgeS000G027082P02AtanRatio = N3.frac (15096369862500000000) (595659578640197943469) := rfl
  have hInt2 : 0 < (595659578640197943469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27865973782 : Int)-1) * 595659578640197943469 < (15096369862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236660775442725813710 rfl
  have hInt4 : (15096369862500000000 : Int) * 1099511627776 ≤ (27865973782 : Int) * 595659578640197943469 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 358998803197472129758 rfl
  have hBridge5 : (rup q11EdgeS000G027082P02AtanRatio) = N3.frac (27865973782) 1099511627776 := root129_rup_cert (27865973782 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082P02AtanUp = N3.frac (13932986891) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27865973782 : Int) * 549755813888 = (13932986891 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G027082P02AtanRatio) = q11EdgeS000G027082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G027082P02AtanH0 : Rat := ((993953428745299539481799726159506716730370276639683897271893836469909573293070216019089675298576315349988894040865340913557 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G027082P02AtanH1 : Rat := ((822038227054303557774268709328929143814383249416598526373895059755208210378642672039727249524199369 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G027082P02AtanH2 : Rat := ((135984837068785941582970699079937321402882002875407842839490658460435843877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G027082P02AtanH3 : Rat := ((16068490737850257426040865771196638828452946146775 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G027082P02AtanH4 : Rat := ((13291195403308050506844287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G027082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082P02AtanP1 : Rat := ((776512494763379435961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G027082P02AtanP2 : Rat := ((602971654523647375955526956716134499993521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G027082P02AtanP3 : Rat := ((468215023725759967410514758237263532267905590944640819134408681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G027082P02AtanP4 : Rat := ((363574816158984765059534413410537047060429360455755151558380903785122329149041977441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G027082P02AtanP5 : Rat := ((282320387528750298513453184289782649386894136717408487657144667693116264396491577182584901696422666155801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G027082P02AtanP6 : Rat := ((219225308442513969193914366235511012386858402280663306520370934186528063873832952405431581639962955143780194019165171528159761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G027082P02AtanH6_exact : hsum (-q11EdgeS000G027082P02AtanDown ^ 2) 6 0 = q11EdgeS000G027082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G027082P02AtanDown = N3.frac (27865973781) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27865973781 : Int) * (27865973781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (776512494763379435961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P02AtanDown ^ 2) = (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) := pow_two q11EdgeS000G027082P02AtanDown
  have hBridge8 : (q11EdgeS000G027082P02AtanDown ^ 2) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P02AtanDown ^ 2)) = N3.frac (-776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G027082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G027082P02AtanH5_exact : hsum (-q11EdgeS000G027082P02AtanDown ^ 2) 5 1 = q11EdgeS000G027082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G027082P02AtanDown = N3.frac (27865973781) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27865973781 : Int) * (27865973781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (776512494763379435961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P02AtanDown ^ 2) = (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) := pow_two q11EdgeS000G027082P02AtanDown
  have hBridge8 : (q11EdgeS000G027082P02AtanDown ^ 2) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P02AtanDown ^ 2)) = N3.frac (-776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-776512494763379435961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P02AtanDown ^ 2)) * q11EdgeS000G027082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082P02AtanDown ^ 2)) * q11EdgeS000G027082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082P02AtanDown ^ 2)) * q11EdgeS000G027082P02AtanH6)) = q11EdgeS000G027082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P02AtanDown ^ 2) 5 0 q11EdgeS000G027082P02AtanH6 q11EdgeS000G027082P02AtanH5 q11EdgeS000G027082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c68c4cf2cb022bda : q11EdgeS000G027082P02AtanH4 = N3.frac (13291195403308050506844287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G027082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P02AtanH4_exact : hsum (-q11EdgeS000G027082P02AtanDown ^ 2) 4 2 = q11EdgeS000G027082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G027082P02AtanDown = N3.frac (27865973781) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27865973781 : Int) * (27865973781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (776512494763379435961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P02AtanDown ^ 2) = (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) := pow_two q11EdgeS000G027082P02AtanDown
  have hBridge8 : (q11EdgeS000G027082P02AtanDown ^ 2) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P02AtanDown ^ 2)) = N3.frac (-776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P02AtanH4 = N3.frac (13291195403308050506844287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c68c4cf2cb022bda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-776512494763379435961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-776512494763379435961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P02AtanDown ^ 2)) * q11EdgeS000G027082P02AtanH5) = N3.frac (-776512494763379435961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-776512494763379435961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291195403308050506844287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082P02AtanDown ^ 2)) * q11EdgeS000G027082P02AtanH5)) = N3.frac (13291195403308050506844287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291195403308050506844287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291195403308050506844287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082P02AtanDown ^ 2)) * q11EdgeS000G027082P02AtanH5)) = q11EdgeS000G027082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P02AtanDown ^ 2) 4 1 q11EdgeS000G027082P02AtanH5 q11EdgeS000G027082P02AtanH4 q11EdgeS000G027082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_13c98ef849988f69 : q11EdgeS000G027082P02AtanH3 = N3.frac (16068490737850257426040865771196638828452946146775) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G027082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P02AtanH3_exact : hsum (-q11EdgeS000G027082P02AtanDown ^ 2) 3 3 = q11EdgeS000G027082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G027082P02AtanDown = N3.frac (27865973781) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27865973781 : Int) * (27865973781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (776512494763379435961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P02AtanDown ^ 2) = (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) := pow_two q11EdgeS000G027082P02AtanDown
  have hBridge8 : (q11EdgeS000G027082P02AtanDown ^ 2) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P02AtanDown ^ 2)) = N3.frac (-776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P02AtanH3 = N3.frac (16068490737850257426040865771196638828452946146775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_13c98ef849988f69
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P02AtanH4 = N3.frac (13291195403308050506844287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c68c4cf2cb022bda
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-776512494763379435961 : Int) * (13291195403308050506844287 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1146753255667810599952484097496341108901689423 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P02AtanDown ^ 2)) * q11EdgeS000G027082P02AtanH4) = N3.frac (-1146753255667810599952484097496341108901689423) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1146753255667810599952484097496341108901689423 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16068490737850257426040865771196638828452946146775 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082P02AtanDown ^ 2)) * q11EdgeS000G027082P02AtanH4)) = N3.frac (16068490737850257426040865771196638828452946146775) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16068490737850257426040865771196638828452946146775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16068490737850257426040865771196638828452946146775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082P02AtanDown ^ 2)) * q11EdgeS000G027082P02AtanH4)) = q11EdgeS000G027082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P02AtanDown ^ 2) 3 2 q11EdgeS000G027082P02AtanH4 q11EdgeS000G027082P02AtanH3 q11EdgeS000G027082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fa24a96a7dda96e6 : q11EdgeS000G027082P02AtanH2 = N3.frac (135984837068785941582970699079937321402882002875407842839490658460435843877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G027082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P02AtanH2_exact : hsum (-q11EdgeS000G027082P02AtanDown ^ 2) 2 4 = q11EdgeS000G027082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G027082P02AtanDown = N3.frac (27865973781) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27865973781 : Int) * (27865973781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (776512494763379435961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P02AtanDown ^ 2) = (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) := pow_two q11EdgeS000G027082P02AtanDown
  have hBridge8 : (q11EdgeS000G027082P02AtanDown ^ 2) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P02AtanDown ^ 2)) = N3.frac (-776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P02AtanH2 = N3.frac (135984837068785941582970699079937321402882002875407842839490658460435843877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fa24a96a7dda96e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P02AtanH3 = N3.frac (16068490737850257426040865771196638828452946146775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_13c98ef849988f69
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-776512494763379435961 : Int) * (16068490737850257426040865771196638828452946146775 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-12477383829930358988641695453480863166851436802963387174603807819175775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P02AtanDown ^ 2)) * q11EdgeS000G027082P02AtanH3) = N3.frac (-12477383829930358988641695453480863166851436802963387174603807819175775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-12477383829930358988641695453480863166851436802963387174603807819175775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135984837068785941582970699079937321402882002875407842839490658460435843877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082P02AtanDown ^ 2)) * q11EdgeS000G027082P02AtanH3)) = N3.frac (135984837068785941582970699079937321402882002875407842839490658460435843877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135984837068785941582970699079937321402882002875407842839490658460435843877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135984837068785941582970699079937321402882002875407842839490658460435843877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082P02AtanDown ^ 2)) * q11EdgeS000G027082P02AtanH3)) = q11EdgeS000G027082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P02AtanDown ^ 2) 2 3 q11EdgeS000G027082P02AtanH3 q11EdgeS000G027082P02AtanH2 q11EdgeS000G027082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cabe673fa7a0649d : q11EdgeS000G027082P02AtanH1 = N3.frac (822038227054303557774268709328929143814383249416598526373895059755208210378642672039727249524199369) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G027082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P02AtanH1_exact : hsum (-q11EdgeS000G027082P02AtanDown ^ 2) 1 5 = q11EdgeS000G027082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G027082P02AtanDown = N3.frac (27865973781) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27865973781 : Int) * (27865973781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (776512494763379435961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P02AtanDown ^ 2) = (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) := pow_two q11EdgeS000G027082P02AtanDown
  have hBridge8 : (q11EdgeS000G027082P02AtanDown ^ 2) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P02AtanDown ^ 2)) = N3.frac (-776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P02AtanH1 = N3.frac (822038227054303557774268709328929143814383249416598526373895059755208210378642672039727249524199369) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cabe673fa7a0649d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P02AtanH2 = N3.frac (135984837068785941582970699079937321402882002875407842839490658460435843877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fa24a96a7dda96e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-776512494763379435961 : Int) * (135984837068785941582970699079937321402882002875407842839490658460435843877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-105593925082274649271549182116140102552663896904263351905319752115461348967979906371051315460797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P02AtanDown ^ 2)) * q11EdgeS000G027082P02AtanH2) = N3.frac (-105593925082274649271549182116140102552663896904263351905319752115461348967979906371051315460797) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-105593925082274649271549182116140102552663896904263351905319752115461348967979906371051315460797 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822038227054303557774268709328929143814383249416598526373895059755208210378642672039727249524199369 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082P02AtanDown ^ 2)) * q11EdgeS000G027082P02AtanH2)) = N3.frac (822038227054303557774268709328929143814383249416598526373895059755208210378642672039727249524199369) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822038227054303557774268709328929143814383249416598526373895059755208210378642672039727249524199369 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822038227054303557774268709328929143814383249416598526373895059755208210378642672039727249524199369 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082P02AtanDown ^ 2)) * q11EdgeS000G027082P02AtanH2)) = q11EdgeS000G027082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P02AtanDown ^ 2) 1 4 q11EdgeS000G027082P02AtanH2 q11EdgeS000G027082P02AtanH1 q11EdgeS000G027082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_efe54f47690aa83e : q11EdgeS000G027082P02AtanH0 = N3.frac (993953428745299539481799726159506716730370276639683897271893836469909573293070216019089675298576315349988894040865340913557) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G027082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P02AtanH0_exact : hsum (-q11EdgeS000G027082P02AtanDown ^ 2) 0 6 = q11EdgeS000G027082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G027082P02AtanDown = N3.frac (27865973781) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27865973781 : Int) * (27865973781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (776512494763379435961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P02AtanDown ^ 2) = (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) := pow_two q11EdgeS000G027082P02AtanDown
  have hBridge8 : (q11EdgeS000G027082P02AtanDown ^ 2) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P02AtanDown ^ 2)) = N3.frac (-776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P02AtanH0 = N3.frac (993953428745299539481799726159506716730370276639683897271893836469909573293070216019089675298576315349988894040865340913557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_efe54f47690aa83e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P02AtanH1 = N3.frac (822038227054303557774268709328929143814383249416598526373895059755208210378642672039727249524199369) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cabe673fa7a0649d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-776512494763379435961 : Int) * (822038227054303557774268709328929143814383249416598526373895059755208210378642672039727249524199369 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-212774318160267535729155061652854886566453599567155167910015798239761183413643913323785714276749752833827168642444036203 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P02AtanDown ^ 2)) * q11EdgeS000G027082P02AtanH1) = N3.frac (-212774318160267535729155061652854886566453599567155167910015798239761183413643913323785714276749752833827168642444036203) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-212774318160267535729155061652854886566453599567155167910015798239761183413643913323785714276749752833827168642444036203 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993953428745299539481799726159506716730370276639683897271893836469909573293070216019089675298576315349988894040865340913557 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082P02AtanDown ^ 2)) * q11EdgeS000G027082P02AtanH1)) = N3.frac (993953428745299539481799726159506716730370276639683897271893836469909573293070216019089675298576315349988894040865340913557) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993953428745299539481799726159506716730370276639683897271893836469909573293070216019089675298576315349988894040865340913557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993953428745299539481799726159506716730370276639683897271893836469909573293070216019089675298576315349988894040865340913557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082P02AtanDown ^ 2)) * q11EdgeS000G027082P02AtanH1)) = q11EdgeS000G027082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P02AtanDown ^ 2) 0 5 q11EdgeS000G027082P02AtanH1 q11EdgeS000G027082P02AtanH0 q11EdgeS000G027082P02AtanH1_exact hBridge33
theorem q11EdgeS000G027082P02AtanP0_exact : (q11EdgeS000G027082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G027082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G027082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a697923d709dc160 : q11EdgeS000G027082P02AtanP1 = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G027082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P02AtanP1_exact : (q11EdgeS000G027082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G027082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G027082P02AtanP1 = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a697923d709dc160
  have hBridge2 : q11EdgeS000G027082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082P02AtanDown = N3.frac (27865973781) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27865973781 : Int) * (27865973781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (776512494763379435961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P02AtanDown ^ 2) = (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) := pow_two q11EdgeS000G027082P02AtanDown
  have hBridge10 : (q11EdgeS000G027082P02AtanDown ^ 2) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (776512494763379435961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (776512494763379435961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P02AtanP0 * (q11EdgeS000G027082P02AtanDown ^ 2)) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (776512494763379435961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (776512494763379435961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P02AtanP0 * (q11EdgeS000G027082P02AtanDown ^ 2)) = q11EdgeS000G027082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P02AtanDown ^ 2) 0 q11EdgeS000G027082P02AtanP0 q11EdgeS000G027082P02AtanP1 q11EdgeS000G027082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d9d43b5628da7ffd : q11EdgeS000G027082P02AtanP2 = N3.frac (602971654523647375955526956716134499993521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G027082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P02AtanP2_exact : (q11EdgeS000G027082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G027082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G027082P02AtanP2 = N3.frac (602971654523647375955526956716134499993521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d9d43b5628da7ffd
  have hBridge2 : q11EdgeS000G027082P02AtanP1 = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a697923d709dc160
  have hBridge3 : q11EdgeS000G027082P02AtanDown = N3.frac (27865973781) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27865973781 : Int) * (27865973781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (776512494763379435961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P02AtanDown ^ 2) = (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) := pow_two q11EdgeS000G027082P02AtanDown
  have hBridge10 : (q11EdgeS000G027082P02AtanDown ^ 2) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (776512494763379435961 : Int) * (776512494763379435961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (602971654523647375955526956716134499993521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P02AtanP1 * (q11EdgeS000G027082P02AtanDown ^ 2)) = N3.frac (602971654523647375955526956716134499993521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (602971654523647375955526956716134499993521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (602971654523647375955526956716134499993521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P02AtanP1 * (q11EdgeS000G027082P02AtanDown ^ 2)) = q11EdgeS000G027082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P02AtanDown ^ 2) 1 q11EdgeS000G027082P02AtanP1 q11EdgeS000G027082P02AtanP2 q11EdgeS000G027082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f336d0a39af90e5b : q11EdgeS000G027082P02AtanP3 = N3.frac (468215023725759967410514758237263532267905590944640819134408681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G027082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P02AtanP3_exact : (q11EdgeS000G027082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G027082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G027082P02AtanP3 = N3.frac (468215023725759967410514758237263532267905590944640819134408681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f336d0a39af90e5b
  have hBridge2 : q11EdgeS000G027082P02AtanP2 = N3.frac (602971654523647375955526956716134499993521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d9d43b5628da7ffd
  have hBridge3 : q11EdgeS000G027082P02AtanDown = N3.frac (27865973781) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27865973781 : Int) * (27865973781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (776512494763379435961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P02AtanDown ^ 2) = (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) := pow_two q11EdgeS000G027082P02AtanDown
  have hBridge10 : (q11EdgeS000G027082P02AtanDown ^ 2) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (602971654523647375955526956716134499993521 : Int) * (776512494763379435961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (468215023725759967410514758237263532267905590944640819134408681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P02AtanP2 * (q11EdgeS000G027082P02AtanDown ^ 2)) = N3.frac (468215023725759967410514758237263532267905590944640819134408681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (468215023725759967410514758237263532267905590944640819134408681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (468215023725759967410514758237263532267905590944640819134408681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P02AtanP2 * (q11EdgeS000G027082P02AtanDown ^ 2)) = q11EdgeS000G027082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P02AtanDown ^ 2) 2 q11EdgeS000G027082P02AtanP2 q11EdgeS000G027082P02AtanP3 q11EdgeS000G027082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8567c5e37761b130 : q11EdgeS000G027082P02AtanP4 = N3.frac (363574816158984765059534413410537047060429360455755151558380903785122329149041977441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G027082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P02AtanP4_exact : (q11EdgeS000G027082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G027082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G027082P02AtanP4 = N3.frac (363574816158984765059534413410537047060429360455755151558380903785122329149041977441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8567c5e37761b130
  have hBridge2 : q11EdgeS000G027082P02AtanP3 = N3.frac (468215023725759967410514758237263532267905590944640819134408681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f336d0a39af90e5b
  have hBridge3 : q11EdgeS000G027082P02AtanDown = N3.frac (27865973781) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27865973781 : Int) * (27865973781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (776512494763379435961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P02AtanDown ^ 2) = (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) := pow_two q11EdgeS000G027082P02AtanDown
  have hBridge10 : (q11EdgeS000G027082P02AtanDown ^ 2) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (468215023725759967410514758237263532267905590944640819134408681 : Int) * (776512494763379435961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (363574816158984765059534413410537047060429360455755151558380903785122329149041977441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P02AtanP3 * (q11EdgeS000G027082P02AtanDown ^ 2)) = N3.frac (363574816158984765059534413410537047060429360455755151558380903785122329149041977441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (363574816158984765059534413410537047060429360455755151558380903785122329149041977441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (363574816158984765059534413410537047060429360455755151558380903785122329149041977441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P02AtanP3 * (q11EdgeS000G027082P02AtanDown ^ 2)) = q11EdgeS000G027082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P02AtanDown ^ 2) 3 q11EdgeS000G027082P02AtanP3 q11EdgeS000G027082P02AtanP4 q11EdgeS000G027082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6c744f075f1858c3 : q11EdgeS000G027082P02AtanP5 = N3.frac (282320387528750298513453184289782649386894136717408487657144667693116264396491577182584901696422666155801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G027082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P02AtanP5_exact : (q11EdgeS000G027082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G027082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G027082P02AtanP5 = N3.frac (282320387528750298513453184289782649386894136717408487657144667693116264396491577182584901696422666155801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6c744f075f1858c3
  have hBridge2 : q11EdgeS000G027082P02AtanP4 = N3.frac (363574816158984765059534413410537047060429360455755151558380903785122329149041977441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8567c5e37761b130
  have hBridge3 : q11EdgeS000G027082P02AtanDown = N3.frac (27865973781) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27865973781 : Int) * (27865973781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (776512494763379435961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P02AtanDown ^ 2) = (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) := pow_two q11EdgeS000G027082P02AtanDown
  have hBridge10 : (q11EdgeS000G027082P02AtanDown ^ 2) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (363574816158984765059534413410537047060429360455755151558380903785122329149041977441 : Int) * (776512494763379435961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (282320387528750298513453184289782649386894136717408487657144667693116264396491577182584901696422666155801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P02AtanP4 * (q11EdgeS000G027082P02AtanDown ^ 2)) = N3.frac (282320387528750298513453184289782649386894136717408487657144667693116264396491577182584901696422666155801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (282320387528750298513453184289782649386894136717408487657144667693116264396491577182584901696422666155801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (282320387528750298513453184289782649386894136717408487657144667693116264396491577182584901696422666155801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P02AtanP4 * (q11EdgeS000G027082P02AtanDown ^ 2)) = q11EdgeS000G027082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P02AtanDown ^ 2) 4 q11EdgeS000G027082P02AtanP4 q11EdgeS000G027082P02AtanP5 q11EdgeS000G027082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f634e58cf188b241 : q11EdgeS000G027082P02AtanP6 = N3.frac (219225308442513969193914366235511012386858402280663306520370934186528063873832952405431581639962955143780194019165171528159761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G027082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P02AtanP6_exact : (q11EdgeS000G027082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G027082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G027082P02AtanP6 = N3.frac (219225308442513969193914366235511012386858402280663306520370934186528063873832952405431581639962955143780194019165171528159761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f634e58cf188b241
  have hBridge2 : q11EdgeS000G027082P02AtanP5 = N3.frac (282320387528750298513453184289782649386894136717408487657144667693116264396491577182584901696422666155801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6c744f075f1858c3
  have hBridge3 : q11EdgeS000G027082P02AtanDown = N3.frac (27865973781) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27865973781 : Int) * (27865973781 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (776512494763379435961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P02AtanDown ^ 2) = (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanDown) := pow_two q11EdgeS000G027082P02AtanDown
  have hBridge10 : (q11EdgeS000G027082P02AtanDown ^ 2) = N3.frac (776512494763379435961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (282320387528750298513453184289782649386894136717408487657144667693116264396491577182584901696422666155801 : Int) * (776512494763379435961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (219225308442513969193914366235511012386858402280663306520370934186528063873832952405431581639962955143780194019165171528159761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P02AtanP5 * (q11EdgeS000G027082P02AtanDown ^ 2)) = N3.frac (219225308442513969193914366235511012386858402280663306520370934186528063873832952405431581639962955143780194019165171528159761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219225308442513969193914366235511012386858402280663306520370934186528063873832952405431581639962955143780194019165171528159761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (219225308442513969193914366235511012386858402280663306520370934186528063873832952405431581639962955143780194019165171528159761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P02AtanP5 * (q11EdgeS000G027082P02AtanDown ^ 2)) = q11EdgeS000G027082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P02AtanDown ^ 2) 5 q11EdgeS000G027082P02AtanP5 q11EdgeS000G027082P02AtanP6 q11EdgeS000G027082P02AtanP5_exact hBridge19
def q11EdgeS000G027082P02AtanSeries : QI := ⟨((435294586140082838601853084255165761862077300390220388096506113477064258229719880158999430022975379079527131454079389698424274892066639626564592804506859235611 : Rat) / (5005 * 2 ^ 520)), ((435294586155707190100888498930067519799880669514886167588122195186636974825789641263508282997000781330011663318430121379869765677917521999449722726932865849061 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G027082P02AtanShifted : QI := ⟨((435294586140082838601853084255165761862077300390220388096506113477064258229719880158999430022975379079527131454079389698424274892066639626564592804506859235611 : Rat) / (5005 * 2 ^ 520)), ((435294586155707190100888498930067519799880669514886167588122195186636974825789641263508282997000781330011663318430121379869765677917521999449722726932865849061 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G027082P02AtanPositive : QI := ⟨((506394591961374443006569245717695602513490133068044159603848547730023975959844950420561136362670397785514898141456979053972407886076572669857756177097078204812875179567437423 : Rat) / (95462799072265625 * 2 ^ 520)), ((506394591961672453862910249047874550191035955266400248473376362421617447973911989626828835834264036655805045147837578682432317532723773952532061497784800623009645514364201361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G027082P02AtanValue : QI := ⟨((53101525511 : Rat) / 34359738368), ((849624408177 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d23266f8f00fd276 : q11EdgeS000G027082P02AtanSeries.lo = N3.frac (435294586140082838601853084255165761862077300390220388096506113477064258229719880158999430022975379079527131454079389698424274892066639626564592804506859235611) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c344f74db0ef0fcc : q11EdgeS000G027082P02AtanSeries.hi = N3.frac (435294586155707190100888498930067519799880669514886167588122195186636974825789641263508282997000781330011663318430121379869765677917521999449722726932865849061) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P02AtanSeries_exact : atser q11EdgeS000G027082P02AtanRatio = q11EdgeS000G027082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G027082P02AtanRatio q11EdgeS000G027082P02AtanDown q11EdgeS000G027082P02AtanUp q11EdgeS000G027082P02AtanH0 q11EdgeS000G027082P02AtanP6 q11EdgeS000G027082P02AtanSeries
    q11EdgeS000G027082P02AtanDown_exact q11EdgeS000G027082P02AtanUp_exact q11EdgeS000G027082P02AtanH0_exact q11EdgeS000G027082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P02AtanDown = N3.frac (27865973781) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G027082P02AtanUp = N3.frac (13932986891) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G027082P02AtanH0 = N3.frac (993953428745299539481799726159506716730370276639683897271893836469909573293070216019089675298576315349988894040865340913557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_efe54f47690aa83e
  have hBridge7 : q11EdgeS000G027082P02AtanP6 = N3.frac (219225308442513969193914366235511012386858402280663306520370934186528063873832952405431581639962955143780194019165171528159761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f634e58cf188b241
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (27865973781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27865973781 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G027082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (27865973781 : Int) * (993953428745299539481799726159506716730370276639683897271893836469909573293070216019089675298576315349988894040865340913557 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (27697480184951568694191205495853793992301892175263148265506491075286001764825592468579959087357930950170378359983940732448805949449017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanH0) = N3.frac (27697480184951568694191205495853793992301892175263148265506491075286001764825592468579959087357930950170378359983940732448805949449017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27865973781 : Int) * (219225308442513969193914366235511012386858402280663306520370934186528063873832952405431581639962955143780194019165171528159761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6108926697190732211283859434277981542308962466912514302785422794436267591328922343703577335968568689847857971765149681312067603205226341 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanP6) = N3.frac (6108926697190732211283859434277981542308962466912514302785422794436267591328922343703577335968568689847857971765149681312067603205226341) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6108926697190732211283859434277981542308962466912514302785422794436267591328922343703577335968568689847857971765149681312067603205226341 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6108926697190732211283859434277981542308962466912514302785422794436267591328922343703577335968568689847857971765149681312067603205226341 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanP6) / (13 : Rat)) = N3.frac (6108926697190732211283859434277981542308962466912514302785422794436267591328922343703577335968568689847857971765149681312067603205226341) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((27697480184951568694191205495853793992301892175263148265506491075286001764825592468579959087357930950170378359983940732448805949449017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6108926697190732211283859434277981542308962466912514302785422794436267591328922343703577335968568689847857971765149681312067603205226341 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (435294586140082838601853084255165761862077300390220388096506113477064258229719880158999430022975379079527131454079389698424274892066639626564592804506859235611 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanH0) - ((q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanP6) / (13 : Rat))) = N3.frac (435294586140082838601853084255165761862077300390220388096506113477064258229719880158999430022975379079527131454079389698424274892066639626564592804506859235611) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((27697480184951568694191205495853793992301892175263148265506491075286001764825592468579959087357930950170378359983940732448805949449017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6108926697190732211283859434277981542308962466912514302785422794436267591328922343703577335968568689847857971765149681312067603205226341 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (435294586140082838606556957812002625664765872154614433884084014576586894242864655710715356068298649284178886002775187589607125530325804881174884858974883518181 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanH0) + ((q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanP6) / (13 : Rat))) = N3.frac (435294586140082838606556957812002625664765872154614433884084014576586894242864655710715356068298649284178886002775187589607125530325804881174884858974883518181) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13932986891 : Int) * 1099511627776 - (27865973781 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G027082P02AtanUp - q11EdgeS000G027082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((435294586140082838606556957812002625664765872154614433884084014576586894242864655710715356068298649284178886002775187589607125530325804881174884858974883518181 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (435294586155707190100888498930067519799880669514886167588122195186636974825789641263508282997000781330011663318430121379869765677917521999449722726932865849061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanH0) + ((q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G027082P02AtanUp - q11EdgeS000G027082P02AtanDown)) = N3.frac (435294586155707190100888498930067519799880669514886167588122195186636974825789641263508282997000781330011663318430121379869765677917521999449722726932865849061) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G027082P02AtanSeries.lo = N3.frac (435294586140082838601853084255165761862077300390220388096506113477064258229719880158999430022975379079527131454079389698424274892066639626564592804506859235611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d23266f8f00fd276
  have hBridge52 : q11EdgeS000G027082P02AtanSeries.hi = N3.frac (435294586155707190100888498930067519799880669514886167588122195186636974825789641263508282997000781330011663318430121379869765677917521999449722726932865849061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c344f74db0ef0fcc
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (435294586140082838601853084255165761862077300390220388096506113477064258229719880158999430022975379079527131454079389698424274892066639626564592804506859235611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (435294586140082838601853084255165761862077300390220388096506113477064258229719880158999430022975379079527131454079389698424274892066639626564592804506859235611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanH0) - ((q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanP6) / (13 : Rat))) = q11EdgeS000G027082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (435294586155707190100888498930067519799880669514886167588122195186636974825789641263508282997000781330011663318430121379869765677917521999449722726932865849061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (435294586155707190100888498930067519799880669514886167588122195186636974825789641263508282997000781330011663318430121379869765677917521999449722726932865849061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanH0) + ((q11EdgeS000G027082P02AtanDown * q11EdgeS000G027082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G027082P02AtanUp - q11EdgeS000G027082P02AtanDown)) = q11EdgeS000G027082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2e1e49721ef92df0 : q11EdgeS000G027082P02AtanShifted.lo = N3.frac (435294586140082838601853084255165761862077300390220388096506113477064258229719880158999430022975379079527131454079389698424274892066639626564592804506859235611) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dc478e7fd5444b8b : q11EdgeS000G027082P02AtanShifted.hi = N3.frac (435294586155707190100888498930067519799880669514886167588122195186636974825789641263508282997000781330011663318430121379869765677917521999449722726932865849061) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P02AtanShifted_exact : atanS q11EdgeS000G027082P02AtanReduced = q11EdgeS000G027082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G027082P02AtanReduced q11EdgeS000G027082P02AtanRatio q11EdgeS000G027082P02AtanIndex q11EdgeS000G027082P02AtanSeries q11EdgeS000G027082P02AtanShifted
    q11EdgeS000G027082P02AtanIndex_exact q11EdgeS000G027082P02AtanRatio_exact q11EdgeS000G027082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P02AtanSeries.lo = N3.frac (435294586140082838601853084255165761862077300390220388096506113477064258229719880158999430022975379079527131454079389698424274892066639626564592804506859235611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d23266f8f00fd276
  have hBridge5 : q11EdgeS000G027082P02AtanSeries.hi = N3.frac (435294586155707190100888498930067519799880669514886167588122195186636974825789641263508282997000781330011663318430121379869765677917521999449722726932865849061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c344f74db0ef0fcc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (435294586140082838601853084255165761862077300390220388096506113477064258229719880158999430022975379079527131454079389698424274892066639626564592804506859235611 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (435294586140082838601853084255165761862077300390220388096506113477064258229719880158999430022975379079527131454079389698424274892066639626564592804506859235611 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G027082P02AtanSeries.lo) = N3.frac (435294586140082838601853084255165761862077300390220388096506113477064258229719880158999430022975379079527131454079389698424274892066639626564592804506859235611) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (435294586155707190100888498930067519799880669514886167588122195186636974825789641263508282997000781330011663318430121379869765677917521999449722726932865849061 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (435294586155707190100888498930067519799880669514886167588122195186636974825789641263508282997000781330011663318430121379869765677917521999449722726932865849061 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G027082P02AtanSeries.hi) = N3.frac (435294586155707190100888498930067519799880669514886167588122195186636974825789641263508282997000781330011663318430121379869765677917521999449722726932865849061) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G027082P02AtanShifted.lo = N3.frac (435294586140082838601853084255165761862077300390220388096506113477064258229719880158999430022975379079527131454079389698424274892066639626564592804506859235611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e1e49721ef92df0
  have hBridge17 : q11EdgeS000G027082P02AtanShifted.hi = N3.frac (435294586155707190100888498930067519799880669514886167588122195186636974825789641263508282997000781330011663318430121379869765677917521999449722726932865849061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc478e7fd5444b8b
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (435294586140082838601853084255165761862077300390220388096506113477064258229719880158999430022975379079527131454079389698424274892066639626564592804506859235611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (435294586140082838601853084255165761862077300390220388096506113477064258229719880158999430022975379079527131454079389698424274892066639626564592804506859235611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G027082P02AtanSeries.lo) = q11EdgeS000G027082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (435294586155707190100888498930067519799880669514886167588122195186636974825789641263508282997000781330011663318430121379869765677917521999449722726932865849061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (435294586155707190100888498930067519799880669514886167588122195186636974825789641263508282997000781330011663318430121379869765677917521999449722726932865849061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G027082P02AtanSeries.hi) = q11EdgeS000G027082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G027082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f385c33813b5c189 : q11EdgeS000G027082P02AtanPositive.lo = N3.frac (506394591961374443006569245717695602513490133068044159603848547730023975959844950420561136362670397785514898141456979053972407886076572669857756177097078204812875179567437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_27a07f8d454d091d : q11EdgeS000G027082P02AtanPositive.hi = N3.frac (506394591961672453862910249047874550191035955266400248473376362421617447973911989626828835834264036655805045147837578682432317532723773952532061497784800623009645514364201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P02AtanPositive_exact : atanP q11EdgeS000G027082P02AtanMagnitude = q11EdgeS000G027082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G027082P02AtanMagnitude q11EdgeS000G027082P02AtanReduced q11EdgeS000G027082P02AtanShifted q11EdgeS000G027082P02AtanPositive
    q11EdgeS000G027082P02AtanReduced_exact q11EdgeS000G027082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P02AtanMagnitude = N3.frac (595659578640197943469) (15096369862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt7 : (1 : Int) * 15096369862500000000 < (595659578640197943469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 580563208777697943468 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G027082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G027082P02AtanShifted.lo = N3.frac (435294586140082838601853084255165761862077300390220388096506113477064258229719880158999430022975379079527131454079389698424274892066639626564592804506859235611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e1e49721ef92df0
  have hBridge24 : q11EdgeS000G027082P02AtanShifted.hi = N3.frac (435294586155707190100888498930067519799880669514886167588122195186636974825789641263508282997000781330011663318430121379869765677917521999449722726932865849061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc478e7fd5444b8b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (435294586155707190100888498930067519799880669514886167588122195186636974825789641263508282997000781330011663318430121379869765677917521999449722726932865849061 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506394591961374443006569245717695602513490133068044159603848547730023975959844950420561136362670397785514898141456979053972407886076572669857756177097078204812875179567437423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082P02AtanShifted.hi) = N3.frac (506394591961374443006569245717695602513490133068044159603848547730023975959844950420561136362670397785514898141456979053972407886076572669857756177097078204812875179567437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (435294586140082838601853084255165761862077300390220388096506113477064258229719880158999430022975379079527131454079389698424274892066639626564592804506859235611 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506394591961672453862910249047874550191035955266400248473376362421617447973911989626828835834264036655805045147837578682432317532723773952532061497784800623009645514364201361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082P02AtanShifted.lo) = N3.frac (506394591961672453862910249047874550191035955266400248473376362421617447973911989626828835834264036655805045147837578682432317532723773952532061497784800623009645514364201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G027082P02AtanPositive.lo = N3.frac (506394591961374443006569245717695602513490133068044159603848547730023975959844950420561136362670397785514898141456979053972407886076572669857756177097078204812875179567437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f385c33813b5c189
  have hBridge46 : q11EdgeS000G027082P02AtanPositive.hi = N3.frac (506394591961672453862910249047874550191035955266400248473376362421617447973911989626828835834264036655805045147837578682432317532723773952532061497784800623009645514364201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27a07f8d454d091d
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (506394591961374443006569245717695602513490133068044159603848547730023975959844950420561136362670397785514898141456979053972407886076572669857756177097078204812875179567437423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506394591961374443006569245717695602513490133068044159603848547730023975959844950420561136362670397785514898141456979053972407886076572669857756177097078204812875179567437423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082P02AtanShifted.hi) = q11EdgeS000G027082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (506394591961672453862910249047874550191035955266400248473376362421617447973911989626828835834264036655805045147837578682432317532723773952532061497784800623009645514364201361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506394591961672453862910249047874550191035955266400248473376362421617447973911989626828835834264036655805045147837578682432317532723773952532061497784800623009645514364201361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082P02AtanShifted.lo) = q11EdgeS000G027082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G027082P02AtanValue_exact : atanI q11EdgeS000G027082P02AtanArgument = q11EdgeS000G027082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G027082P02AtanArgument q11EdgeS000G027082P02AtanMagnitude q11EdgeS000G027082P02AtanPositive q11EdgeS000G027082P02AtanValue
    q11EdgeS000G027082P02AtanMagnitude_exact q11EdgeS000G027082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P02AtanArgument = N3.frac (595659578640197943469) (15096369862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt7 : (0 : Int) * 15096369862500000000 ≤ (595659578640197943469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595659578640197943469 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G027082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082P02AtanPositive.lo = N3.frac (506394591961374443006569245717695602513490133068044159603848547730023975959844950420561136362670397785514898141456979053972407886076572669857756177097078204812875179567437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f385c33813b5c189
  have hBridge10 : q11EdgeS000G027082P02AtanPositive.hi = N3.frac (506394591961672453862910249047874550191035955266400248473376362421617447973911989626828835834264036655805045147837578682432317532723773952532061497784800623009645514364201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27a07f8d454d091d
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1699248816352 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (506394591961374443006569245717695602513490133068044159603848547730023975959844950420561136362670397785514898141456979053972407886076572669857756177097078204812875179567437423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 294329309903509280593816447398841059703270687009575445471033257381067651909757313661401744870187863241641047845370477722662922430805894282708783930713470968901416527748661248 rfl
  have hInt13 : (506394591961374443006569245717695602513490133068044159603848547730023975959844950420561136362670397785514898141456979053972407886076572669857756177097078204812875179567437423 : Int) * 1099511627776 < ((1699248816352 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33337089946894520594503841253601615433615181799335339956244208565355341110350609282413591371635142889162709235798285385359724949437233561929401680983066631098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G027082P02AtanPositive.lo) = N3.frac (1699248816352) 1099511627776 := root129_rdn_cert (1699248816352 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1699248816354 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (506394591961672453862910249047874550191035955266400248473376362421617447973911989626828835834264036655805045147837578682432317532723773952532061497784800623009645514364201361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 294329311803521742303587705051540114709162842416107876105781628876996106561858658340283355708190117510703846439097786157589538158503316037445962128594886847319828135344603135 rfl
  have hInt17 : (506394591961672453862910249047874550191035955266400248473376362421617447973911989626828835834264036655805045147837578682432317532723773952532061497784800623009645514364201361 : Int) * 1099511627776 ≤ (1699248816354 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33337088046882058884732583600902560427723026392802909321495837069426886458249264603531980533632888620099910642070976950433109221739811807192223483101650752680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G027082P02AtanPositive.hi) = N3.frac (1699248816354) 1099511627776 := root129_rup_cert (1699248816354 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G027082P02AtanValue.lo = N3.frac (53101525511) (34359738368) := rfl
  have hBridge20 : q11EdgeS000G027082P02AtanValue.hi = N3.frac (849624408177) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1699248816352 : Int) * 34359738368 = (53101525511 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G027082P02AtanPositive.lo) = q11EdgeS000G027082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1699248816354 : Int) * 549755813888 = (849624408177 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G027082P02AtanPositive.hi) = q11EdgeS000G027082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G027082P02 : EV := ⟨⟨((-661746949441 : Rat) / 1099511627776), ((-330873474719 : Rat) / 549755813888)⟩, ⟨((1418240251909 : Rat) / 2199023255552), ((1418240251911 : Rat) / 2199023255552)⟩, ⟨((53101525511 : Rat) / 34359738368), ((849624408177 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G027082P02AtU_exact : edge q11EdgeS000G027082P02U q11EdgeS000G027082Y = q11EdgeS000G027082P02 := by
  refine q11Edge082_exact q11EdgeS000G027082P02U q11EdgeS000G027082Y q11EdgeS000G027082P02LogArgument q11EdgeS000G027082P02AtanArgument q11EdgeS000G027082P02LogValue q11EdgeS000G027082P02AtanValue q11EdgeS000G027082P02
    q11EdgeS000G027082P02LogArgument_exact q11EdgeS000G027082P02AtanArgument_exact q11EdgeS000G027082P02LogValue_exact q11EdgeS000G027082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P02U = N3.frac (595659578640197943469) (312639066994466405000) := rfl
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
  have hInt18 : (0 : Int) * 312639066994466405000 ≤ (595659578640197943469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595659578640197943469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G027082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62527813398893281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62527813398893280 rfl
  have hInt22 : (0 : Int) * 62527813398893281 ≤ (3019273972500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3019273972500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G027082P02LogValue.lo = N3.frac (1418240251909) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G027082P02LogValue.hi = N3.frac (1418240251911) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1418240251909 : Int) * (2199023255552 : Int) = (1418240251909 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P02LogValue.lo) = N3.frac (1418240251909) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1418240251911 : Int) * (2199023255552 : Int) = (1418240251911 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P02LogValue.hi) = N3.frac (1418240251911) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G027082P02AtanValue.lo = N3.frac (53101525511) (34359738368) := rfl
  have hBridge37 : q11EdgeS000G027082P02AtanValue.hi = N3.frac (849624408177) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1418240251909 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780783003643 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P02LogValue.lo) - (1 : Rat)) = N3.frac (-780783003643) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (595659578640197943469 : Int) * (-780783003643 : Int) * (687500578914911345892193730560000 : Int) = (-465080874959417515881797335057567 : Int) * 312639066994466405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P02LogValue.lo) - (1 : Rat))) = N3.frac (-465080874959417515881797335057567) (687500578914911345892193730560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (67138728409659311122284544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3019273972500000 : Int) * (53101525511 : Int) * (67138728409659311122284544 : Int) = (5010251683606470701484375 : Int) * 62527813398893281 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS000G027082Y * q11EdgeS000G027082P02AtanValue.lo) = N3.frac (5010251683606470701484375) (67138728409659311122284544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (67138728409659311122284544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-465080874959417515881797335057567 : Int) * 67138728409659311122284544 + (5010251683606470701484375 : Int) * 687500578914911345892193730560000) * (687500578914911345892193730560000 : Int) = (-413775897719287255898597335057567 : Int) * 687500578914911345892193730560000 * 67138728409659311122284544 := rfl
  have hBridge57 : ((q11EdgeS000G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P02AtanValue.lo)) = N3.frac (-413775897719287255898597335057567) (687500578914911345892193730560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1418240251911 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780783003641 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P02LogValue.hi) - (1 : Rat)) = N3.frac (-780783003641) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (595659578640197943469 : Int) * (-780783003641 : Int) * (687500578914911345892193730560000 : Int) = (-465080874958226196724516939170629 : Int) * 312639066994466405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P02LogValue.hi) - (1 : Rat))) = N3.frac (-465080874958226196724516939170629) (687500578914911345892193730560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074219654554548977956552704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3019273972500000 : Int) * (849624408177 : Int) * (1074219654554548977956552704 : Int) = (80164026937797883535390625 : Int) * 62527813398893281 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G027082Y * q11EdgeS000G027082P02AtanValue.hi) = N3.frac (80164026937797883535390625) (1074219654554548977956552704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074219654554548977956552704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-465080874958226196724516939170629 : Int) * 1074219654554548977956552704 + (80164026937797883535390625 : Int) * 687500578914911345892193730560000) * (687500578914911345892193730560000 : Int) = (-413775897718035551261866939170629 : Int) * 687500578914911345892193730560000 * 1074219654554548977956552704 := rfl
  have hBridge77 : ((q11EdgeS000G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P02AtanValue.hi)) = N3.frac (-413775897718035551261866939170629) (687500578914911345892193730560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687500578914911345892193730560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-661746949441 : Int) * 687500578914911345892193730560000 ≤ (-413775897719287255898597335057567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54852407519774189144333780779008 rfl
  have hInt80 : (-413775897719287255898597335057567 : Int) * 1099511627776 < ((-661746949441 : Int)+1) * 687500578914911345892193730560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 632648171395137156747859949780991 rfl
  have hBridge81 : (rdn ((q11EdgeS000G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P02AtanValue.lo))) = N3.frac (-661746949441) 1099511627776 := root129_rdn_cert (-661746949441 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687500578914911345892193730560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-661746949438 : Int)-1) * 687500578914911345892193730560000 < (-413775897718035551261866939170629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56115052316155837464041956048895 rfl
  have hInt84 : (-413775897718035551261866939170629 : Int) * 1099511627776 ≤ (-661746949438 : Int) * 687500578914911345892193730560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 631385526598755508428151774511104 rfl
  have hBridge85 : (rup ((q11EdgeS000G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P02AtanValue.hi))) = N3.frac (-661746949438) 1099511627776 := root129_rup_cert (-661746949438 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G027082P02.g.lo = N3.frac (-661746949441) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-661746949441 : Int) * 1099511627776 = (-661746949441 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P02AtanValue.lo))) = q11EdgeS000G027082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G027082P02.g.hi = N3.frac (-330873474719) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-661746949438 : Int) * 549755813888 = (-330873474719 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P02AtanValue.hi))) = q11EdgeS000G027082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G027082P02.l.lo = N3.frac (1418240251909) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1418240251909 : Int) * 2199023255552 = (1418240251909 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P02LogValue.lo) = q11EdgeS000G027082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G027082P02.l.hi = N3.frac (1418240251911) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1418240251911 : Int) * 2199023255552 = (1418240251911 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P02LogValue.hi) = q11EdgeS000G027082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G027082P02.a.lo = N3.frac (53101525511) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (53101525511 : Int) * 34359738368 = (53101525511 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS000G027082P02AtanValue.lo = q11EdgeS000G027082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G027082P02.a.hi = N3.frac (849624408177) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (849624408177 : Int) * 549755813888 = (849624408177 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G027082P02AtanValue.hi = q11EdgeS000G027082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G027082P02_exact : edge (q11EdgeS000G027082X - pinnedEdge 2) q11EdgeS000G027082Y = q11EdgeS000G027082P02 := by
  rw [q11EdgeS000G027082P02U_exact]
  exact q11EdgeS000G027082P02AtU_exact

end Li2Lean.P0.Q11Data
end
