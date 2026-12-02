/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G008.Coordinates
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
def q11EdgeS000G008082P05U : Rat := ((3828391062187310412877 : Rat) / 2500106260059197802500)
def q11EdgeS000G008082P05LogArgument : Rat := ((14657971220976780855216383201520152207417129 : Rat) / 6250531311587189193220491679820829006250000)
def q11EdgeS000G008082P05AtanArgument : Rat := ((3828391062187310412877 : Rat) / 37324200475000000000)
theorem q11EdgeS000G008082P05U_exact : q11EdgeS000G008082X - pinnedEdge 5 = q11EdgeS000G008082P05U := by
  have hBridge1 : q11EdgeS000G008082X = N3.frac (12031968079478216980129) (5000212520118395605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500106260059197802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031968079478216980129 : Int) * 32 - (28 : Int) * 5000212520118395605000) * (2500106260059197802500 : Int) = (3828391062187310412877 : Int) * 5000212520118395605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G008082X - pinnedEdge 5) = N3.frac (3828391062187310412877) (2500106260059197802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G008082P05U = N3.frac (3828391062187310412877) (2500106260059197802500) := rfl
  have hInt9 : (2500106260059197802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500106260059197802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3828391062187310412877 : Int) * 2500106260059197802500 = (3828391062187310412877 : Int) * 2500106260059197802500 := rfl
  have hBridge12 : (q11EdgeS000G008082X - pinnedEdge 5) = q11EdgeS000G008082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G008082P05LogArgument_exact : q11EdgeS000G008082P05U ^ 2 + q11EdgeS000G008082Y ^ 2 = q11EdgeS000G008082P05LogArgument := by
  have hBridge1 : q11EdgeS000G008082P05U = N3.frac (3828391062187310412877) (2500106260059197802500) := rfl
  have hInt2 : (2500106260059197802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500106260059197802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6250531311587189193220491679820829006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3828391062187310412877 : Int) * (3828391062187310412877 : Int) * (6250531311587189193220491679820829006250000 : Int) = (14656578125035682864990758201520152207417129 : Int) * 2500106260059197802500 * 2500106260059197802500 := rfl
  have hBridge6 : (q11EdgeS000G008082P05U * q11EdgeS000G008082P05U) = N3.frac (14656578125035682864990758201520152207417129) (6250531311587189193220491679820829006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P05U ^ 2) = (q11EdgeS000G008082P05U * q11EdgeS000G008082P05U) := pow_two q11EdgeS000G008082P05U
  have hBridge8 : (q11EdgeS000G008082P05U ^ 2) = N3.frac (14656578125035682864990758201520152207417129) (6250531311587189193220491679820829006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt10 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000085009853950270915278668771332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14929680190000000 : Int) * (14929680190000000 : Int) * (1000085009853950270915278668771332641 : Int) = (222895350575678436100000000000000 : Int) * 1000042504023679121 * 1000042504023679121 := rfl
  have hBridge14 : (q11EdgeS000G008082Y * q11EdgeS000G008082Y) = N3.frac (222895350575678436100000000000000) (1000085009853950270915278668771332641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G008082Y ^ 2) = (q11EdgeS000G008082Y * q11EdgeS000G008082Y) := pow_two q11EdgeS000G008082Y
  have hBridge16 : (q11EdgeS000G008082Y ^ 2) = N3.frac (222895350575678436100000000000000) (1000085009853950270915278668771332641) := hBridge15.trans hBridge14
  have hInt17 : (6250531311587189193220491679820829006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000085009853950270915278668771332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6250531311587189193220491679820829006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14656578125035682864990758201520152207417129 : Int) * 1000085009853950270915278668771332641 + (222895350575678436100000000000000 : Int) * 6250531311587189193220491679820829006250000) * (6250531311587189193220491679820829006250000 : Int) = (14657971220976780855216383201520152207417129 : Int) * 6250531311587189193220491679820829006250000 * 1000085009853950270915278668771332641 := rfl
  have hBridge21 : ((q11EdgeS000G008082P05U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = N3.frac (14657971220976780855216383201520152207417129) (6250531311587189193220491679820829006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G008082P05LogArgument = N3.frac (14657971220976780855216383201520152207417129) (6250531311587189193220491679820829006250000) := rfl
  have hInt23 : (6250531311587189193220491679820829006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6250531311587189193220491679820829006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14657971220976780855216383201520152207417129 : Int) * 6250531311587189193220491679820829006250000 = (14657971220976780855216383201520152207417129 : Int) * 6250531311587189193220491679820829006250000 := rfl
  have hBridge26 : ((q11EdgeS000G008082P05U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = q11EdgeS000G008082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G008082P05AtanArgument_exact : q11EdgeS000G008082P05U / q11EdgeS000G008082Y = q11EdgeS000G008082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G008082P05U = N3.frac (3828391062187310412877) (2500106260059197802500) := rfl
  have hBridge2 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt3 : (2500106260059197802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37324200475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14929680190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3828391062187310412877 : Int) * 1000042504023679121 * (37324200475000000000 : Int) = (3828391062187310412877 : Int) * 2500106260059197802500 * (14929680190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G008082P05U / q11EdgeS000G008082Y) = N3.frac (3828391062187310412877) (37324200475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G008082P05AtanArgument = N3.frac (3828391062187310412877) (37324200475000000000) := rfl
  have hInt10 : (37324200475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37324200475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3828391062187310412877 : Int) * 37324200475000000000 = (3828391062187310412877 : Int) * 37324200475000000000 := rfl
  have hBridge13 : (q11EdgeS000G008082P05U / q11EdgeS000G008082Y) = q11EdgeS000G008082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G008082P05LogK : Int := 1
def q11EdgeS000G008082P05LogDown : Rat := ((644609593715 : Rat) / 549755813888)
def q11EdgeS000G008082P05LogUp : Rat := ((1289219187431 : Rat) / 1099511627776)
def q11EdgeS000G008082P05LogY : Rat := ((94853779827 : Rat) / 1194365407603)
theorem q11EdgeS000G008082P05LogK_exact : logRed q11EdgeS000G008082P05LogArgument = q11EdgeS000G008082P05LogK := by
  have hBridge1 : q11EdgeS000G008082P05LogArgument = N3.frac (14657971220976780855216383201520152207417129) (6250531311587189193220491679820829006250000) := rfl
  have hInt2 : (6250531311587189193220491679820829006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2368967623997094055817294269626393156138969 : Int) * 14657971220976780855216383201520152207417129 + (-5555409216429901026016253867835428945342348 : Int) * 6250531311587189193220491679820829006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G008082P05LogArgument.num = (14657971220976780855216383201520152207417129 : Int) ∧ q11EdgeS000G008082P05LogArgument.den = (6250531311587189193220491679820829006250000 : Nat) := N3.canonical hInt2 (2368967623997094055817294269626393156138969) (-5555409216429901026016253867835428945342348) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14657971220976780855216383201520152207417129 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14657971220976780855216383201520152207417129 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14657971220976780855216383201520152207417129 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6250531311587189193220491679820829006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6250531311587189193220491679820829006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6250531311587189193220491679820829006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6250531311587189193220491679820829006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12501062623174378386440983359641658012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14657971220976780855216383201520152207417129 : Int) * 1 * (12501062623174378386440983359641658012500000 : Int) = (14657971220976780855216383201520152207417129 : Int) * 6250531311587189193220491679820829006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G008082P05LogArgument / pow2z (1 : Int)) = N3.frac (14657971220976780855216383201520152207417129) (12501062623174378386440983359641658012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12501062623174378386440983359641658012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12501062623174378386440983359641658012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14657971220976780855216383201520152207417129 : Int) * 3 ≤ (4 : Int) * 12501062623174378386440983359641658012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6030336829767170980114783834006175427748613 rfl
  have hBridge42 : (q11EdgeS000G008082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12501062623174378386440983359641658012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12501062623174378386440983359641658012499999 rfl
  have hInt45 : (2 : Int) * 12501062623174378386440983359641658012500000 ≤ (14657971220976780855216383201520152207417129 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18971788416581585792767182885277140597251387 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G008082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G008082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G008082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14657971220976780855216383201520152207417129 : Int) - (Nat.log2 6250531311587189193220491679820829006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G008082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G008082P05LogDown_exact : rdn (q11EdgeS000G008082P05LogArgument / pow2z q11EdgeS000G008082P05LogK) = q11EdgeS000G008082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G008082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G008082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P05LogArgument = N3.frac (14657971220976780855216383201520152207417129) (6250531311587189193220491679820829006250000) := rfl
  have hInt10 : (6250531311587189193220491679820829006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12501062623174378386440983359641658012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14657971220976780855216383201520152207417129 : Int) * 1 * (12501062623174378386440983359641658012500000 : Int) = (14657971220976780855216383201520152207417129 : Int) * 6250531311587189193220491679820829006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P05LogArgument / pow2z q11EdgeS000G008082P05LogK) = N3.frac (14657971220976780855216383201520152207417129) (12501062623174378386440983359641658012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12501062623174378386440983359641658012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1289219187430 : Int) * 12501062623174378386440983359641658012500000 ≤ (14657971220976780855216383201520152207417129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9526124256599778039434992391288304539575104 rfl
  have hInt18 : (14657971220976780855216383201520152207417129 : Int) * 1099511627776 < ((1289219187430 : Int)+1) * 12501062623174378386440983359641658012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2974938366574600347005990968353353472924895 rfl
  have hBridge19 : (rdn (q11EdgeS000G008082P05LogArgument / pow2z q11EdgeS000G008082P05LogK)) = N3.frac (1289219187430) 1099511627776 := root129_rdn_cert (1289219187430 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082P05LogDown = N3.frac (644609593715) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289219187430 : Int) * 549755813888 = (644609593715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G008082P05LogArgument / pow2z q11EdgeS000G008082P05LogK)) = q11EdgeS000G008082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082P05LogUp_exact : rup (q11EdgeS000G008082P05LogArgument / pow2z q11EdgeS000G008082P05LogK) = q11EdgeS000G008082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G008082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G008082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P05LogArgument = N3.frac (14657971220976780855216383201520152207417129) (6250531311587189193220491679820829006250000) := rfl
  have hInt10 : (6250531311587189193220491679820829006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12501062623174378386440983359641658012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14657971220976780855216383201520152207417129 : Int) * 1 * (12501062623174378386440983359641658012500000 : Int) = (14657971220976780855216383201520152207417129 : Int) * 6250531311587189193220491679820829006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P05LogArgument / pow2z q11EdgeS000G008082P05LogK) = N3.frac (14657971220976780855216383201520152207417129) (12501062623174378386440983359641658012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12501062623174378386440983359641658012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1289219187431 : Int)-1) * 12501062623174378386440983359641658012500000 < (14657971220976780855216383201520152207417129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9526124256599778039434992391288304539575103 rfl
  have hInt18 : (14657971220976780855216383201520152207417129 : Int) * 1099511627776 ≤ (1289219187431 : Int) * 12501062623174378386440983359641658012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2974938366574600347005990968353353472924896 rfl
  have hBridge19 : (rup (q11EdgeS000G008082P05LogArgument / pow2z q11EdgeS000G008082P05LogK)) = N3.frac (1289219187431) 1099511627776 := root129_rup_cert (1289219187431 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082P05LogUp = N3.frac (1289219187431) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289219187431 : Int) * 1099511627776 = (1289219187431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G008082P05LogArgument / pow2z q11EdgeS000G008082P05LogK)) = q11EdgeS000G008082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082P05LogY_exact : logCoordinate q11EdgeS000G008082P05LogDown = q11EdgeS000G008082P05LogY := by
  have hBridge1 : q11EdgeS000G008082P05LogDown = N3.frac (644609593715) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((644609593715 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (94853779827 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G008082P05LogDown - (1 : Rat)) = N3.frac (94853779827) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((644609593715 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1194365407603 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G008082P05LogDown + (1 : Rat)) = N3.frac (1194365407603) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94853779827 : Int) * 549755813888 * (1194365407603 : Int) = (94853779827 : Int) * 549755813888 * (1194365407603 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G008082P05LogDown - (1 : Rat)) / (q11EdgeS000G008082P05LogDown + (1 : Rat))) = N3.frac (94853779827) (1194365407603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G008082P05LogDown = ((q11EdgeS000G008082P05LogDown - (1 : Rat)) / (q11EdgeS000G008082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G008082P05LogDown = N3.frac (94853779827) (1194365407603) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G008082P05LogY = N3.frac (94853779827) (1194365407603) := rfl
  have hInt23 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94853779827 : Int) * 1194365407603 = (94853779827 : Int) * 1194365407603 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G008082P05LogDown = q11EdgeS000G008082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G008082P05LogH0 : Rat := ((2279021677112077513527164960404972686515667690733130679239098076415894669186572959564277866491765222938484780237724755458668 : Rat) / 2274222195821111297669679691254177134597100335749979226750468552405238543767006980891848292460210572083736436826154129313865)
def q11EdgeS000G008082P05LogH1 : Rat := ((1600317941623446587605218878886740561092715944291422659580949837339868206164591116561729341235517121 : Rat) / 4782772414152625273771464174371390272558762660222862863177864648581253797921158493617434069653065955)
def q11EdgeS000G008082P05LogH2 : Rat := ((224530728092152446946204587379251193380997232409319063522738042176461695328 : Rat) / 1117593913969651129374063167646642380841292343402987376596260653395332388665)
def q11EdgeS000G008082P05LogH3 : Rat := ((22494572760528328327023509537835393482858047036711 : Rat) / 156689390385299571305490934794344967234784559687837)
def q11EdgeS000G008082P05LogH4 : Rat := ((15772571151592704561611060 : Rat) / 141224363960989352690355291)
def q11EdgeS000G008082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082P05LogP1 : Rat := ((8997239547468992149929 : Rat) / 1426508726878680330205609)
def q11EdgeS000G008082P05LogP2 : Rat := ((80950319474540034646367457721021025614705041 : Rat) / 2034927147861033393577804347978506067984215060881)
def q11EdgeS000G008082P05LogP3 : Rat := ((728329415756580923722851378928602886105847841125509522975784092089 : Rat) / 2902841334986106829543021214666603586600759333514252926224053645182681529)
def q11EdgeS000G008082P05LogP4 : Rat := ((6552954223030095590977240269646957203079738740286063172311625690982616846836337430811681 : Rat) / 4140928497101840063871397553568303266284642995863950530889926102667752205992345016118990536496161)
def q11EdgeS000G008082P05LogP5 : Rat := ((58958498888200318311775966827071346803934457729015148998688825006427940901479384632699461396424973559716520649 : Rat) / 5907070638496392980960206990270589959992468404545400588962255980273346866927290859459346214182365122295419316431569167049)
def q11EdgeS000G008082P05LogP6 : Rat := ((530463737856322508722862628035348390055331933771745692099436133107501342726400647470549034417076260925140534596743337289954032383921 : Rat) / 8426487816103922886046755305617596938598763047766726669624814966187337882883539623642957611143984101657060786309439911548454657926618951037777841)
theorem q11EdgeS000G008082P05LogH6_exact : hsum (q11EdgeS000G008082P05LogY ^ 2) 6 0 = q11EdgeS000G008082P05LogH6 := by
  have hBridge1 : q11EdgeS000G008082P05LogY = N3.frac (94853779827) (1194365407603) := rfl
  have hInt2 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94853779827 : Int) * (94853779827 : Int) * (1426508726878680330205609 : Int) = (8997239547468992149929 : Int) * 1194365407603 * 1194365407603 := rfl
  have hBridge6 : (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) = N3.frac (8997239547468992149929) (1426508726878680330205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P05LogY ^ 2) = (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) := pow_two q11EdgeS000G008082P05LogY
  have hBridge8 : (q11EdgeS000G008082P05LogY ^ 2) = N3.frac (8997239547468992149929) (1426508726878680330205609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G008082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G008082P05LogH5_exact : hsum (q11EdgeS000G008082P05LogY ^ 2) 5 1 = q11EdgeS000G008082P05LogH5 := by
  have hBridge1 : q11EdgeS000G008082P05LogY = N3.frac (94853779827) (1194365407603) := rfl
  have hInt2 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94853779827 : Int) * (94853779827 : Int) * (1426508726878680330205609 : Int) = (8997239547468992149929 : Int) * 1194365407603 * 1194365407603 := rfl
  have hBridge6 : (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) = N3.frac (8997239547468992149929) (1426508726878680330205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P05LogY ^ 2) = (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) := pow_two q11EdgeS000G008082P05LogY
  have hBridge8 : (q11EdgeS000G008082P05LogY ^ 2) = N3.frac (8997239547468992149929) (1426508726878680330205609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8997239547468992149929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1426508726878680330205609 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G008082P05LogY ^ 2) * q11EdgeS000G008082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082P05LogY ^ 2) * q11EdgeS000G008082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082P05LogY ^ 2) * q11EdgeS000G008082P05LogH6)) = q11EdgeS000G008082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P05LogY ^ 2) 5 0 q11EdgeS000G008082P05LogH6 q11EdgeS000G008082P05LogH5 q11EdgeS000G008082P05LogH6_exact hBridge32
theorem q11EdgeS000G008082P05LogH4_exact : hsum (q11EdgeS000G008082P05LogY ^ 2) 4 2 = q11EdgeS000G008082P05LogH4 := by
  have hBridge1 : q11EdgeS000G008082P05LogY = N3.frac (94853779827) (1194365407603) := rfl
  have hInt2 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94853779827 : Int) * (94853779827 : Int) * (1426508726878680330205609 : Int) = (8997239547468992149929 : Int) * 1194365407603 * 1194365407603 := rfl
  have hBridge6 : (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) = N3.frac (8997239547468992149929) (1426508726878680330205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P05LogY ^ 2) = (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) := pow_two q11EdgeS000G008082P05LogY
  have hBridge8 : (q11EdgeS000G008082P05LogY ^ 2) = N3.frac (8997239547468992149929) (1426508726878680330205609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P05LogH4 = N3.frac (15772571151592704561611060) (141224363960989352690355291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15691595995665483632261699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8997239547468992149929 : Int) * (1 : Int) * (15691595995665483632261699 : Int) = (8997239547468992149929 : Int) * 1426508726878680330205609 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G008082P05LogY ^ 2) * q11EdgeS000G008082P05LogH5) = N3.frac (8997239547468992149929) (15691595995665483632261699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15691595995665483632261699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (141224363960989352690355291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15691595995665483632261699 + (8997239547468992149929 : Int) * 9) * (141224363960989352690355291 : Int) = (15772571151592704561611060 : Int) * 9 * 15691595995665483632261699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082P05LogY ^ 2) * q11EdgeS000G008082P05LogH5)) = N3.frac (15772571151592704561611060) (141224363960989352690355291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (141224363960989352690355291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (141224363960989352690355291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15772571151592704561611060 : Int) * 141224363960989352690355291 = (15772571151592704561611060 : Int) * 141224363960989352690355291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082P05LogY ^ 2) * q11EdgeS000G008082P05LogH5)) = q11EdgeS000G008082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P05LogY ^ 2) 4 1 q11EdgeS000G008082P05LogH5 q11EdgeS000G008082P05LogH4 q11EdgeS000G008082P05LogH5_exact hBridge32
theorem q11EdgeS000G008082P05LogH3_exact : hsum (q11EdgeS000G008082P05LogY ^ 2) 3 3 = q11EdgeS000G008082P05LogH3 := by
  have hBridge1 : q11EdgeS000G008082P05LogY = N3.frac (94853779827) (1194365407603) := rfl
  have hInt2 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94853779827 : Int) * (94853779827 : Int) * (1426508726878680330205609 : Int) = (8997239547468992149929 : Int) * 1194365407603 * 1194365407603 := rfl
  have hBridge6 : (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) = N3.frac (8997239547468992149929) (1426508726878680330205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P05LogY ^ 2) = (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) := pow_two q11EdgeS000G008082P05LogY
  have hBridge8 : (q11EdgeS000G008082P05LogY ^ 2) = N3.frac (8997239547468992149929) (1426508726878680330205609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P05LogH3 = N3.frac (22494572760528328327023509537835393482858047036711) (156689390385299571305490934794344967234784559687837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P05LogH4 = N3.frac (15772571151592704561611060) (141224363960989352690355291) := rfl
  have hInt19 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (141224363960989352690355291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22384198626471367329355847827763566747826365669691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8997239547468992149929 : Int) * (15772571151592704561611060 : Int) * (22384198626471367329355847827763566747826365669691 : Int) = (15767733436708713952523101438832390718811623860 : Int) * 1426508726878680330205609 * 141224363960989352690355291 := rfl
  have hBridge23 : ((q11EdgeS000G008082P05LogY ^ 2) * q11EdgeS000G008082P05LogH4) = N3.frac (15767733436708713952523101438832390718811623860) (22384198626471367329355847827763566747826365669691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22384198626471367329355847827763566747826365669691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (156689390385299571305490934794344967234784559687837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22384198626471367329355847827763566747826365669691 + (15767733436708713952523101438832390718811623860 : Int) * 7) * (156689390385299571305490934794344967234784559687837 : Int) = (22494572760528328327023509537835393482858047036711 : Int) * 7 * 22384198626471367329355847827763566747826365669691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082P05LogY ^ 2) * q11EdgeS000G008082P05LogH4)) = N3.frac (22494572760528328327023509537835393482858047036711) (156689390385299571305490934794344967234784559687837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156689390385299571305490934794344967234784559687837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (156689390385299571305490934794344967234784559687837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22494572760528328327023509537835393482858047036711 : Int) * 156689390385299571305490934794344967234784559687837 = (22494572760528328327023509537835393482858047036711 : Int) * 156689390385299571305490934794344967234784559687837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082P05LogY ^ 2) * q11EdgeS000G008082P05LogH4)) = q11EdgeS000G008082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P05LogY ^ 2) 3 2 q11EdgeS000G008082P05LogH4 q11EdgeS000G008082P05LogH3 q11EdgeS000G008082P05LogH4_exact hBridge32
theorem q11EdgeS000G008082P05LogH2_exact : hsum (q11EdgeS000G008082P05LogY ^ 2) 2 4 = q11EdgeS000G008082P05LogH2 := by
  have hBridge1 : q11EdgeS000G008082P05LogY = N3.frac (94853779827) (1194365407603) := rfl
  have hInt2 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94853779827 : Int) * (94853779827 : Int) * (1426508726878680330205609 : Int) = (8997239547468992149929 : Int) * 1194365407603 * 1194365407603 := rfl
  have hBridge6 : (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) = N3.frac (8997239547468992149929) (1426508726878680330205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P05LogY ^ 2) = (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) := pow_two q11EdgeS000G008082P05LogY
  have hBridge8 : (q11EdgeS000G008082P05LogY ^ 2) = N3.frac (8997239547468992149929) (1426508726878680330205609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P05LogH2 = N3.frac (224530728092152446946204587379251193380997232409319063522738042176461695328) (1117593913969651129374063167646642380841292343402987376596260653395332388665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P05LogH3 = N3.frac (22494572760528328327023509537835393482858047036711) (156689390385299571305490934794344967234784559687837) := rfl
  have hInt19 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (156689390385299571305490934794344967234784559687837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223518782793930225874812633529328476168258468680597475319252130679066477733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8997239547468992149929 : Int) * (22494572760528328327023509537835393482858047036711 : Int) * (223518782793930225874812633529328476168258468680597475319252130679066477733 : Int) = (202389059644444214278390769984543442547752745744317640697182299479043519 : Int) * 1426508726878680330205609 * 156689390385299571305490934794344967234784559687837 := rfl
  have hBridge23 : ((q11EdgeS000G008082P05LogY ^ 2) * q11EdgeS000G008082P05LogH3) = N3.frac (202389059644444214278390769984543442547752745744317640697182299479043519) (223518782793930225874812633529328476168258468680597475319252130679066477733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (223518782793930225874812633529328476168258468680597475319252130679066477733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1117593913969651129374063167646642380841292343402987376596260653395332388665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 223518782793930225874812633529328476168258468680597475319252130679066477733 + (202389059644444214278390769984543442547752745744317640697182299479043519 : Int) * 5) * (1117593913969651129374063167646642380841292343402987376596260653395332388665 : Int) = (224530728092152446946204587379251193380997232409319063522738042176461695328 : Int) * 5 * 223518782793930225874812633529328476168258468680597475319252130679066477733 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082P05LogY ^ 2) * q11EdgeS000G008082P05LogH3)) = N3.frac (224530728092152446946204587379251193380997232409319063522738042176461695328) (1117593913969651129374063167646642380841292343402987376596260653395332388665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1117593913969651129374063167646642380841292343402987376596260653395332388665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1117593913969651129374063167646642380841292343402987376596260653395332388665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (224530728092152446946204587379251193380997232409319063522738042176461695328 : Int) * 1117593913969651129374063167646642380841292343402987376596260653395332388665 = (224530728092152446946204587379251193380997232409319063522738042176461695328 : Int) * 1117593913969651129374063167646642380841292343402987376596260653395332388665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082P05LogY ^ 2) * q11EdgeS000G008082P05LogH3)) = q11EdgeS000G008082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P05LogY ^ 2) 2 3 q11EdgeS000G008082P05LogH3 q11EdgeS000G008082P05LogH2 q11EdgeS000G008082P05LogH3_exact hBridge32
theorem q11EdgeS000G008082P05LogH1_exact : hsum (q11EdgeS000G008082P05LogY ^ 2) 1 5 = q11EdgeS000G008082P05LogH1 := by
  have hBridge1 : q11EdgeS000G008082P05LogY = N3.frac (94853779827) (1194365407603) := rfl
  have hInt2 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94853779827 : Int) * (94853779827 : Int) * (1426508726878680330205609 : Int) = (8997239547468992149929 : Int) * 1194365407603 * 1194365407603 := rfl
  have hBridge6 : (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) = N3.frac (8997239547468992149929) (1426508726878680330205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P05LogY ^ 2) = (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) := pow_two q11EdgeS000G008082P05LogY
  have hBridge8 : (q11EdgeS000G008082P05LogY ^ 2) = N3.frac (8997239547468992149929) (1426508726878680330205609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P05LogH1 = N3.frac (1600317941623446587605218878886740561092715944291422659580949837339868206164591116561729341235517121) (4782772414152625273771464174371390272558762660222862863177864648581253797921158493617434069653065955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P05LogH2 = N3.frac (224530728092152446946204587379251193380997232409319063522738042176461695328) (1117593913969651129374063167646642380841292343402987376596260653395332388665) := rfl
  have hInt19 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1117593913969651129374063167646642380841292343402987376596260653395332388665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1594257471384208424590488058123796757519587553407620954392621549527084599307052831205811356551021985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8997239547468992149929 : Int) * (224530728092152446946204587379251193380997232409319063522738042176461695328 : Int) * (1594257471384208424590488058123796757519587553407620954392621549527084599307052831205811356551021985 : Int) = (2020156746412721004910273587647934524376130294600568396109429270927868952512761785305994894831712 : Int) * 1426508726878680330205609 * 1117593913969651129374063167646642380841292343402987376596260653395332388665 := rfl
  have hBridge23 : ((q11EdgeS000G008082P05LogY ^ 2) * q11EdgeS000G008082P05LogH2) = N3.frac (2020156746412721004910273587647934524376130294600568396109429270927868952512761785305994894831712) (1594257471384208424590488058123796757519587553407620954392621549527084599307052831205811356551021985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1594257471384208424590488058123796757519587553407620954392621549527084599307052831205811356551021985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4782772414152625273771464174371390272558762660222862863177864648581253797921158493617434069653065955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1594257471384208424590488058123796757519587553407620954392621549527084599307052831205811356551021985 + (2020156746412721004910273587647934524376130294600568396109429270927868952512761785305994894831712 : Int) * 3) * (4782772414152625273771464174371390272558762660222862863177864648581253797921158493617434069653065955 : Int) = (1600317941623446587605218878886740561092715944291422659580949837339868206164591116561729341235517121 : Int) * 3 * 1594257471384208424590488058123796757519587553407620954392621549527084599307052831205811356551021985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082P05LogY ^ 2) * q11EdgeS000G008082P05LogH2)) = N3.frac (1600317941623446587605218878886740561092715944291422659580949837339868206164591116561729341235517121) (4782772414152625273771464174371390272558762660222862863177864648581253797921158493617434069653065955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4782772414152625273771464174371390272558762660222862863177864648581253797921158493617434069653065955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4782772414152625273771464174371390272558762660222862863177864648581253797921158493617434069653065955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1600317941623446587605218878886740561092715944291422659580949837339868206164591116561729341235517121 : Int) * 4782772414152625273771464174371390272558762660222862863177864648581253797921158493617434069653065955 = (1600317941623446587605218878886740561092715944291422659580949837339868206164591116561729341235517121 : Int) * 4782772414152625273771464174371390272558762660222862863177864648581253797921158493617434069653065955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082P05LogY ^ 2) * q11EdgeS000G008082P05LogH2)) = q11EdgeS000G008082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P05LogY ^ 2) 1 4 q11EdgeS000G008082P05LogH2 q11EdgeS000G008082P05LogH1 q11EdgeS000G008082P05LogH2_exact hBridge32
theorem q11EdgeS000G008082P05LogH0_exact : hsum (q11EdgeS000G008082P05LogY ^ 2) 0 6 = q11EdgeS000G008082P05LogH0 := by
  have hBridge1 : q11EdgeS000G008082P05LogY = N3.frac (94853779827) (1194365407603) := rfl
  have hInt2 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94853779827 : Int) * (94853779827 : Int) * (1426508726878680330205609 : Int) = (8997239547468992149929 : Int) * 1194365407603 * 1194365407603 := rfl
  have hBridge6 : (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) = N3.frac (8997239547468992149929) (1426508726878680330205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P05LogY ^ 2) = (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) := pow_two q11EdgeS000G008082P05LogY
  have hBridge8 : (q11EdgeS000G008082P05LogY ^ 2) = N3.frac (8997239547468992149929) (1426508726878680330205609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P05LogH0 = N3.frac (2279021677112077513527164960404972686515667690733130679239098076415894669186572959564277866491765222938484780237724755458668) (2274222195821111297669679691254177134597100335749979226750468552405238543767006980891848292460210572083736436826154129313865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P05LogH1 = N3.frac (1600317941623446587605218878886740561092715944291422659580949837339868206164591116561729341235517121) (4782772414152625273771464174371390272558762660222862863177864648581253797921158493617434069653065955) := rfl
  have hInt19 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4782772414152625273771464174371390272558762660222862863177864648581253797921158493617434069653065955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2274222195821111297669679691254177134597100335749979226750468552405238543767006980891848292460210572083736436826154129313865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8997239547468992149929 : Int) * (1600317941623446587605218878886740561092715944291422659580949837339868206164591116561729341235517121 : Int) * (2274222195821111297669679691254177134597100335749979226750468552405238543767006980891848292460210572083736436826154129313865 : Int) = (4799481290966215857485269150795551918567354983151452488629524010656125419565978672429574031554650854748343411570626144803 : Int) * 1426508726878680330205609 * 4782772414152625273771464174371390272558762660222862863177864648581253797921158493617434069653065955 := rfl
  have hBridge23 : ((q11EdgeS000G008082P05LogY ^ 2) * q11EdgeS000G008082P05LogH1) = N3.frac (4799481290966215857485269150795551918567354983151452488629524010656125419565978672429574031554650854748343411570626144803) (2274222195821111297669679691254177134597100335749979226750468552405238543767006980891848292460210572083736436826154129313865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2274222195821111297669679691254177134597100335749979226750468552405238543767006980891848292460210572083736436826154129313865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2274222195821111297669679691254177134597100335749979226750468552405238543767006980891848292460210572083736436826154129313865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2274222195821111297669679691254177134597100335749979226750468552405238543767006980891848292460210572083736436826154129313865 + (4799481290966215857485269150795551918567354983151452488629524010656125419565978672429574031554650854748343411570626144803 : Int) * 1) * (2274222195821111297669679691254177134597100335749979226750468552405238543767006980891848292460210572083736436826154129313865 : Int) = (2279021677112077513527164960404972686515667690733130679239098076415894669186572959564277866491765222938484780237724755458668 : Int) * 1 * 2274222195821111297669679691254177134597100335749979226750468552405238543767006980891848292460210572083736436826154129313865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082P05LogY ^ 2) * q11EdgeS000G008082P05LogH1)) = N3.frac (2279021677112077513527164960404972686515667690733130679239098076415894669186572959564277866491765222938484780237724755458668) (2274222195821111297669679691254177134597100335749979226750468552405238543767006980891848292460210572083736436826154129313865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2274222195821111297669679691254177134597100335749979226750468552405238543767006980891848292460210572083736436826154129313865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2274222195821111297669679691254177134597100335749979226750468552405238543767006980891848292460210572083736436826154129313865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2279021677112077513527164960404972686515667690733130679239098076415894669186572959564277866491765222938484780237724755458668 : Int) * 2274222195821111297669679691254177134597100335749979226750468552405238543767006980891848292460210572083736436826154129313865 = (2279021677112077513527164960404972686515667690733130679239098076415894669186572959564277866491765222938484780237724755458668 : Int) * 2274222195821111297669679691254177134597100335749979226750468552405238543767006980891848292460210572083736436826154129313865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082P05LogY ^ 2) * q11EdgeS000G008082P05LogH1)) = q11EdgeS000G008082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P05LogY ^ 2) 0 5 q11EdgeS000G008082P05LogH1 q11EdgeS000G008082P05LogH0 q11EdgeS000G008082P05LogH1_exact hBridge32
theorem q11EdgeS000G008082P05LogP0_exact : (q11EdgeS000G008082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G008082P05LogP0 := by
  have hBridge1 : q11EdgeS000G008082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G008082P05LogP1_exact : (q11EdgeS000G008082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G008082P05LogP1 := by
  have hBridge1 : q11EdgeS000G008082P05LogP1 = N3.frac (8997239547468992149929) (1426508726878680330205609) := rfl
  have hBridge2 : q11EdgeS000G008082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082P05LogY = N3.frac (94853779827) (1194365407603) := rfl
  have hInt4 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94853779827 : Int) * (94853779827 : Int) * (1426508726878680330205609 : Int) = (8997239547468992149929 : Int) * 1194365407603 * 1194365407603 := rfl
  have hBridge8 : (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) = N3.frac (8997239547468992149929) (1426508726878680330205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P05LogY ^ 2) = (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) := pow_two q11EdgeS000G008082P05LogY
  have hBridge10 : (q11EdgeS000G008082P05LogY ^ 2) = N3.frac (8997239547468992149929) (1426508726878680330205609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8997239547468992149929 : Int) * (1426508726878680330205609 : Int) = (8997239547468992149929 : Int) * 1 * 1426508726878680330205609 := rfl
  have hBridge15 : (q11EdgeS000G008082P05LogP0 * (q11EdgeS000G008082P05LogY ^ 2)) = N3.frac (8997239547468992149929) (1426508726878680330205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8997239547468992149929 : Int) * 1426508726878680330205609 = (8997239547468992149929 : Int) * 1426508726878680330205609 := rfl
  have hBridge19 : (q11EdgeS000G008082P05LogP0 * (q11EdgeS000G008082P05LogY ^ 2)) = q11EdgeS000G008082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P05LogY ^ 2) 0 q11EdgeS000G008082P05LogP0 q11EdgeS000G008082P05LogP1 q11EdgeS000G008082P05LogP0_exact hBridge19
theorem q11EdgeS000G008082P05LogP2_exact : (q11EdgeS000G008082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G008082P05LogP2 := by
  have hBridge1 : q11EdgeS000G008082P05LogP2 = N3.frac (80950319474540034646367457721021025614705041) (2034927147861033393577804347978506067984215060881) := rfl
  have hBridge2 : q11EdgeS000G008082P05LogP1 = N3.frac (8997239547468992149929) (1426508726878680330205609) := rfl
  have hBridge3 : q11EdgeS000G008082P05LogY = N3.frac (94853779827) (1194365407603) := rfl
  have hInt4 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94853779827 : Int) * (94853779827 : Int) * (1426508726878680330205609 : Int) = (8997239547468992149929 : Int) * 1194365407603 * 1194365407603 := rfl
  have hBridge8 : (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) = N3.frac (8997239547468992149929) (1426508726878680330205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P05LogY ^ 2) = (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) := pow_two q11EdgeS000G008082P05LogY
  have hBridge10 : (q11EdgeS000G008082P05LogY ^ 2) = N3.frac (8997239547468992149929) (1426508726878680330205609) := hBridge9.trans hBridge8
  have hInt11 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2034927147861033393577804347978506067984215060881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8997239547468992149929 : Int) * (8997239547468992149929 : Int) * (2034927147861033393577804347978506067984215060881 : Int) = (80950319474540034646367457721021025614705041 : Int) * 1426508726878680330205609 * 1426508726878680330205609 := rfl
  have hBridge15 : (q11EdgeS000G008082P05LogP1 * (q11EdgeS000G008082P05LogY ^ 2)) = N3.frac (80950319474540034646367457721021025614705041) (2034927147861033393577804347978506067984215060881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2034927147861033393577804347978506067984215060881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2034927147861033393577804347978506067984215060881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80950319474540034646367457721021025614705041 : Int) * 2034927147861033393577804347978506067984215060881 = (80950319474540034646367457721021025614705041 : Int) * 2034927147861033393577804347978506067984215060881 := rfl
  have hBridge19 : (q11EdgeS000G008082P05LogP1 * (q11EdgeS000G008082P05LogY ^ 2)) = q11EdgeS000G008082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P05LogY ^ 2) 1 q11EdgeS000G008082P05LogP1 q11EdgeS000G008082P05LogP2 q11EdgeS000G008082P05LogP1_exact hBridge19
theorem q11EdgeS000G008082P05LogP3_exact : (q11EdgeS000G008082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G008082P05LogP3 := by
  have hBridge1 : q11EdgeS000G008082P05LogP3 = N3.frac (728329415756580923722851378928602886105847841125509522975784092089) (2902841334986106829543021214666603586600759333514252926224053645182681529) := rfl
  have hBridge2 : q11EdgeS000G008082P05LogP2 = N3.frac (80950319474540034646367457721021025614705041) (2034927147861033393577804347978506067984215060881) := rfl
  have hBridge3 : q11EdgeS000G008082P05LogY = N3.frac (94853779827) (1194365407603) := rfl
  have hInt4 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94853779827 : Int) * (94853779827 : Int) * (1426508726878680330205609 : Int) = (8997239547468992149929 : Int) * 1194365407603 * 1194365407603 := rfl
  have hBridge8 : (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) = N3.frac (8997239547468992149929) (1426508726878680330205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P05LogY ^ 2) = (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) := pow_two q11EdgeS000G008082P05LogY
  have hBridge10 : (q11EdgeS000G008082P05LogY ^ 2) = N3.frac (8997239547468992149929) (1426508726878680330205609) := hBridge9.trans hBridge8
  have hInt11 : (2034927147861033393577804347978506067984215060881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2902841334986106829543021214666603586600759333514252926224053645182681529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80950319474540034646367457721021025614705041 : Int) * (8997239547468992149929 : Int) * (2902841334986106829543021214666603586600759333514252926224053645182681529 : Int) = (728329415756580923722851378928602886105847841125509522975784092089 : Int) * 2034927147861033393577804347978506067984215060881 * 1426508726878680330205609 := rfl
  have hBridge15 : (q11EdgeS000G008082P05LogP2 * (q11EdgeS000G008082P05LogY ^ 2)) = N3.frac (728329415756580923722851378928602886105847841125509522975784092089) (2902841334986106829543021214666603586600759333514252926224053645182681529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2902841334986106829543021214666603586600759333514252926224053645182681529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2902841334986106829543021214666603586600759333514252926224053645182681529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (728329415756580923722851378928602886105847841125509522975784092089 : Int) * 2902841334986106829543021214666603586600759333514252926224053645182681529 = (728329415756580923722851378928602886105847841125509522975784092089 : Int) * 2902841334986106829543021214666603586600759333514252926224053645182681529 := rfl
  have hBridge19 : (q11EdgeS000G008082P05LogP2 * (q11EdgeS000G008082P05LogY ^ 2)) = q11EdgeS000G008082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P05LogY ^ 2) 2 q11EdgeS000G008082P05LogP2 q11EdgeS000G008082P05LogP3 q11EdgeS000G008082P05LogP2_exact hBridge19
theorem q11EdgeS000G008082P05LogP4_exact : (q11EdgeS000G008082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G008082P05LogP4 := by
  have hBridge1 : q11EdgeS000G008082P05LogP4 = N3.frac (6552954223030095590977240269646957203079738740286063172311625690982616846836337430811681) (4140928497101840063871397553568303266284642995863950530889926102667752205992345016118990536496161) := rfl
  have hBridge2 : q11EdgeS000G008082P05LogP3 = N3.frac (728329415756580923722851378928602886105847841125509522975784092089) (2902841334986106829543021214666603586600759333514252926224053645182681529) := rfl
  have hBridge3 : q11EdgeS000G008082P05LogY = N3.frac (94853779827) (1194365407603) := rfl
  have hInt4 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94853779827 : Int) * (94853779827 : Int) * (1426508726878680330205609 : Int) = (8997239547468992149929 : Int) * 1194365407603 * 1194365407603 := rfl
  have hBridge8 : (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) = N3.frac (8997239547468992149929) (1426508726878680330205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P05LogY ^ 2) = (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) := pow_two q11EdgeS000G008082P05LogY
  have hBridge10 : (q11EdgeS000G008082P05LogY ^ 2) = N3.frac (8997239547468992149929) (1426508726878680330205609) := hBridge9.trans hBridge8
  have hInt11 : (2902841334986106829543021214666603586600759333514252926224053645182681529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4140928497101840063871397553568303266284642995863950530889926102667752205992345016118990536496161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (728329415756580923722851378928602886105847841125509522975784092089 : Int) * (8997239547468992149929 : Int) * (4140928497101840063871397553568303266284642995863950530889926102667752205992345016118990536496161 : Int) = (6552954223030095590977240269646957203079738740286063172311625690982616846836337430811681 : Int) * 2902841334986106829543021214666603586600759333514252926224053645182681529 * 1426508726878680330205609 := rfl
  have hBridge15 : (q11EdgeS000G008082P05LogP3 * (q11EdgeS000G008082P05LogY ^ 2)) = N3.frac (6552954223030095590977240269646957203079738740286063172311625690982616846836337430811681) (4140928497101840063871397553568303266284642995863950530889926102667752205992345016118990536496161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4140928497101840063871397553568303266284642995863950530889926102667752205992345016118990536496161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4140928497101840063871397553568303266284642995863950530889926102667752205992345016118990536496161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6552954223030095590977240269646957203079738740286063172311625690982616846836337430811681 : Int) * 4140928497101840063871397553568303266284642995863950530889926102667752205992345016118990536496161 = (6552954223030095590977240269646957203079738740286063172311625690982616846836337430811681 : Int) * 4140928497101840063871397553568303266284642995863950530889926102667752205992345016118990536496161 := rfl
  have hBridge19 : (q11EdgeS000G008082P05LogP3 * (q11EdgeS000G008082P05LogY ^ 2)) = q11EdgeS000G008082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P05LogY ^ 2) 3 q11EdgeS000G008082P05LogP3 q11EdgeS000G008082P05LogP4 q11EdgeS000G008082P05LogP3_exact hBridge19
theorem q11EdgeS000G008082P05LogP5_exact : (q11EdgeS000G008082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G008082P05LogP5 := by
  have hBridge1 : q11EdgeS000G008082P05LogP5 = N3.frac (58958498888200318311775966827071346803934457729015148998688825006427940901479384632699461396424973559716520649) (5907070638496392980960206990270589959992468404545400588962255980273346866927290859459346214182365122295419316431569167049) := rfl
  have hBridge2 : q11EdgeS000G008082P05LogP4 = N3.frac (6552954223030095590977240269646957203079738740286063172311625690982616846836337430811681) (4140928497101840063871397553568303266284642995863950530889926102667752205992345016118990536496161) := rfl
  have hBridge3 : q11EdgeS000G008082P05LogY = N3.frac (94853779827) (1194365407603) := rfl
  have hInt4 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94853779827 : Int) * (94853779827 : Int) * (1426508726878680330205609 : Int) = (8997239547468992149929 : Int) * 1194365407603 * 1194365407603 := rfl
  have hBridge8 : (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) = N3.frac (8997239547468992149929) (1426508726878680330205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P05LogY ^ 2) = (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) := pow_two q11EdgeS000G008082P05LogY
  have hBridge10 : (q11EdgeS000G008082P05LogY ^ 2) = N3.frac (8997239547468992149929) (1426508726878680330205609) := hBridge9.trans hBridge8
  have hInt11 : (4140928497101840063871397553568303266284642995863950530889926102667752205992345016118990536496161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5907070638496392980960206990270589959992468404545400588962255980273346866927290859459346214182365122295419316431569167049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6552954223030095590977240269646957203079738740286063172311625690982616846836337430811681 : Int) * (8997239547468992149929 : Int) * (5907070638496392980960206990270589959992468404545400588962255980273346866927290859459346214182365122295419316431569167049 : Int) = (58958498888200318311775966827071346803934457729015148998688825006427940901479384632699461396424973559716520649 : Int) * 4140928497101840063871397553568303266284642995863950530889926102667752205992345016118990536496161 * 1426508726878680330205609 := rfl
  have hBridge15 : (q11EdgeS000G008082P05LogP4 * (q11EdgeS000G008082P05LogY ^ 2)) = N3.frac (58958498888200318311775966827071346803934457729015148998688825006427940901479384632699461396424973559716520649) (5907070638496392980960206990270589959992468404545400588962255980273346866927290859459346214182365122295419316431569167049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5907070638496392980960206990270589959992468404545400588962255980273346866927290859459346214182365122295419316431569167049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5907070638496392980960206990270589959992468404545400588962255980273346866927290859459346214182365122295419316431569167049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58958498888200318311775966827071346803934457729015148998688825006427940901479384632699461396424973559716520649 : Int) * 5907070638496392980960206990270589959992468404545400588962255980273346866927290859459346214182365122295419316431569167049 = (58958498888200318311775966827071346803934457729015148998688825006427940901479384632699461396424973559716520649 : Int) * 5907070638496392980960206990270589959992468404545400588962255980273346866927290859459346214182365122295419316431569167049 := rfl
  have hBridge19 : (q11EdgeS000G008082P05LogP4 * (q11EdgeS000G008082P05LogY ^ 2)) = q11EdgeS000G008082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P05LogY ^ 2) 4 q11EdgeS000G008082P05LogP4 q11EdgeS000G008082P05LogP5 q11EdgeS000G008082P05LogP4_exact hBridge19
theorem q11EdgeS000G008082P05LogP6_exact : (q11EdgeS000G008082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G008082P05LogP6 := by
  have hBridge1 : q11EdgeS000G008082P05LogP6 = N3.frac (530463737856322508722862628035348390055331933771745692099436133107501342726400647470549034417076260925140534596743337289954032383921) (8426487816103922886046755305617596938598763047766726669624814966187337882883539623642957611143984101657060786309439911548454657926618951037777841) := rfl
  have hBridge2 : q11EdgeS000G008082P05LogP5 = N3.frac (58958498888200318311775966827071346803934457729015148998688825006427940901479384632699461396424973559716520649) (5907070638496392980960206990270589959992468404545400588962255980273346866927290859459346214182365122295419316431569167049) := rfl
  have hBridge3 : q11EdgeS000G008082P05LogY = N3.frac (94853779827) (1194365407603) := rfl
  have hInt4 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94853779827 : Int) * (94853779827 : Int) * (1426508726878680330205609 : Int) = (8997239547468992149929 : Int) * 1194365407603 * 1194365407603 := rfl
  have hBridge8 : (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) = N3.frac (8997239547468992149929) (1426508726878680330205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P05LogY ^ 2) = (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) := pow_two q11EdgeS000G008082P05LogY
  have hBridge10 : (q11EdgeS000G008082P05LogY ^ 2) = N3.frac (8997239547468992149929) (1426508726878680330205609) := hBridge9.trans hBridge8
  have hInt11 : (5907070638496392980960206990270589959992468404545400588962255980273346866927290859459346214182365122295419316431569167049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8426487816103922886046755305617596938598763047766726669624814966187337882883539623642957611143984101657060786309439911548454657926618951037777841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58958498888200318311775966827071346803934457729015148998688825006427940901479384632699461396424973559716520649 : Int) * (8997239547468992149929 : Int) * (8426487816103922886046755305617596938598763047766726669624814966187337882883539623642957611143984101657060786309439911548454657926618951037777841 : Int) = (530463737856322508722862628035348390055331933771745692099436133107501342726400647470549034417076260925140534596743337289954032383921 : Int) * 5907070638496392980960206990270589959992468404545400588962255980273346866927290859459346214182365122295419316431569167049 * 1426508726878680330205609 := rfl
  have hBridge15 : (q11EdgeS000G008082P05LogP5 * (q11EdgeS000G008082P05LogY ^ 2)) = N3.frac (530463737856322508722862628035348390055331933771745692099436133107501342726400647470549034417076260925140534596743337289954032383921) (8426487816103922886046755305617596938598763047766726669624814966187337882883539623642957611143984101657060786309439911548454657926618951037777841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8426487816103922886046755305617596938598763047766726669624814966187337882883539623642957611143984101657060786309439911548454657926618951037777841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8426487816103922886046755305617596938598763047766726669624814966187337882883539623642957611143984101657060786309439911548454657926618951037777841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (530463737856322508722862628035348390055331933771745692099436133107501342726400647470549034417076260925140534596743337289954032383921 : Int) * 8426487816103922886046755305617596938598763047766726669624814966187337882883539623642957611143984101657060786309439911548454657926618951037777841 = (530463737856322508722862628035348390055331933771745692099436133107501342726400647470549034417076260925140534596743337289954032383921 : Int) * 8426487816103922886046755305617596938598763047766726669624814966187337882883539623642957611143984101657060786309439911548454657926618951037777841 := rfl
  have hBridge19 : (q11EdgeS000G008082P05LogP5 * (q11EdgeS000G008082P05LogY ^ 2)) = q11EdgeS000G008082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P05LogY ^ 2) 5 q11EdgeS000G008082P05LogP5 q11EdgeS000G008082P05LogP6 q11EdgeS000G008082P05LogP5_exact hBridge19
def q11EdgeS000G008082P05LogPositive : QI := ⟨((468566681303 : Rat) / 549755813888), ((58570835163 : Rat) / 68719476736)⟩
theorem q11EdgeS000G008082P05LogPositive_exact : logPos q11EdgeS000G008082P05LogArgument q11EdgeS000G008082P05LogK = q11EdgeS000G008082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G008082P05LogArgument q11EdgeS000G008082P05LogK q11EdgeS000G008082P05LogDown q11EdgeS000G008082P05LogUp q11EdgeS000G008082P05LogY q11EdgeS000G008082P05LogH0 q11EdgeS000G008082P05LogP6 q11EdgeS000G008082P05LogPositive
    q11EdgeS000G008082P05LogDown_exact q11EdgeS000G008082P05LogUp_exact q11EdgeS000G008082P05LogY_exact q11EdgeS000G008082P05LogH0_exact q11EdgeS000G008082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P05LogDown = N3.frac (644609593715) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G008082P05LogUp = N3.frac (1289219187431) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G008082P05LogY = N3.frac (94853779827) (1194365407603) := rfl
  have hBridge7 : q11EdgeS000G008082P05LogH0 = N3.frac (2279021677112077513527164960404972686515667690733130679239098076415894669186572959564277866491765222938484780237724755458668) (2274222195821111297669679691254177134597100335749979226750468552405238543767006980891848292460210572083736436826154129313865) := rfl
  have hBridge8 : q11EdgeS000G008082P05LogP6 = N3.frac (530463737856322508722862628035348390055331933771745692099436133107501342726400647470549034417076260925140534596743337289954032383921) (8426487816103922886046755305617596938598763047766726669624814966187337882883539623642957611143984101657060786309439911548454657926618951037777841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (644609593715 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644609593714 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G008082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1194365407603 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1194365407602 rfl
  have hInt15 : (0 : Int) * 1194365407603 ≤ (94853779827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94853779827 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G008082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2274222195821111297669679691254177134597100335749979226750468552405238543767006980891848292460210572083736436826154129313865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2716252319891671278313675248499246467639428335689912091856606133764716099358727447796238818284278951586001682417092436308855941444315595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94853779827 : Int) * (2279021677112077513527164960404972686515667690733130679239098076415894669186572959564277866491765222938484780237724755458668 : Int) * (2716252319891671278313675248499246467639428335689912091856606133764716099358727447796238818284278951586001682417092436308855941444315595 : Int) = (216173820381749285670663319337762451962705834922697905662964368830412494234246192691181786602459199365182605309659624673703910870690436 : Int) * 1194365407603 * 2274222195821111297669679691254177134597100335749979226750468552405238543767006980891848292460210572083736436826154129313865 := rfl
  have hBridge21 : (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogH0) = N3.frac (216173820381749285670663319337762451962705834922697905662964368830412494234246192691181786602459199365182605309659624673703910870690436) (2716252319891671278313675248499246467639428335689912091856606133764716099358727447796238818284278951586001682417092436308855941444315595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2716252319891671278313675248499246467639428335689912091856606133764716099358727447796238818284278951586001682417092436308855941444315595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2716252319891671278313675248499246467639428335689912091856606133764716099358727447796238818284278951586001682417092436308855941444315595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (216173820381749285670663319337762451962705834922697905662964368830412494234246192691181786602459199365182605309659624673703910870690436 : Int) * (2716252319891671278313675248499246467639428335689912091856606133764716099358727447796238818284278951586001682417092436308855941444315595 : Int) = (432347640763498571341326638675524903925411669845395811325928737660824988468492385382363573204918398730365210619319249347407821741380872 : Int) * 1 * 2716252319891671278313675248499246467639428335689912091856606133764716099358727447796238818284278951586001682417092436308855941444315595 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogH0)) = N3.frac (432347640763498571341326638675524903925411669845395811325928737660824988468492385382363573204918398730365210619319249347407821741380872) (2716252319891671278313675248499246467639428335689912091856606133764716099358727447796238818284278951586001682417092436308855941444315595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8426487816103922886046755305617596938598763047766726669624814966187337882883539623642957611143984101657060786309439911548454657926618951037777841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10064305555142675165200513021909564003218876591217521057627532846173794473347681879571722282974435746696987193763421882043206314399290178319899830917326325123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94853779827 : Int) * (530463737856322508722862628035348390055331933771745692099436133107501342726400647470549034417076260925140534596743337289954032383921 : Int) * (10064305555142675165200513021909564003218876591217521057627532846173794473347681879571722282974435746696987193763421882043206314399290178319899830917326325123 : Int) = (50316490596831060202302698680831533763547371593387311551835648360627197685076874915361702577404796942861683597672568746530498646695270468961667 : Int) * 1194365407603 * 8426487816103922886046755305617596938598763047766726669624814966187337882883539623642957611143984101657060786309439911548454657926618951037777841 := rfl
  have hBridge31 : (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogP6) = N3.frac (50316490596831060202302698680831533763547371593387311551835648360627197685076874915361702577404796942861683597672568746530498646695270468961667) (10064305555142675165200513021909564003218876591217521057627532846173794473347681879571722282974435746696987193763421882043206314399290178319899830917326325123) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1194365407603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (94853779827 : Int) * (94853779827 : Int) * (1426508726878680330205609 : Int) = (8997239547468992149929 : Int) * 1194365407603 * 1194365407603 := rfl
  have hBridge36 : (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) = N3.frac (8997239547468992149929) (1426508726878680330205609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G008082P05LogY ^ 2) = (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogY) := pow_two q11EdgeS000G008082P05LogY
  have hBridge38 : (q11EdgeS000G008082P05LogY ^ 2) = N3.frac (8997239547468992149929) (1426508726878680330205609) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1426508726878680330205609 - (8997239547468992149929 : Int) * 1) * (1426508726878680330205609 : Int) = (1417511487331211338055680 : Int) * 1 * 1426508726878680330205609 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G008082P05LogY ^ 2)) = N3.frac (1417511487331211338055680) (1426508726878680330205609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (10064305555142675165200513021909564003218876591217521057627532846173794473347681879571722282974435746696987193763421882043206314399290178319899830917326325123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1426508726878680330205609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10000828223211678436378633875982525709746718941113790296530053657723541176915906277766560552435019220909723965064051805029984442602691925284255284503469096960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1417511487331211338055680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (50316490596831060202302698680831533763547371593387311551835648360627197685076874915361702577404796942861683597672568746530498646695270468961667 : Int) * 1426508726878680330205609 * (10000828223211678436378633875982525709746718941113790296530053657723541176915906277766560552435019220909723965064051805029984442602691925284255284503469096960 : Int) = (50316490596831060202302698680831533763547371593387311551835648360627197685076874915361702577404796942861683597672568746530498646695270468961667 : Int) * 10064305555142675165200513021909564003218876591217521057627532846173794473347681879571722282974435746696987193763421882043206314399290178319899830917326325123 * (1417511487331211338055680 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogP6) / ((1 : Rat) - (q11EdgeS000G008082P05LogY ^ 2))) = N3.frac (50316490596831060202302698680831533763547371593387311551835648360627197685076874915361702577404796942861683597672568746530498646695270468961667) (10000828223211678436378633875982525709746718941113790296530053657723541176915906277766560552435019220909723965064051805029984442602691925284255284503469096960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10000828223211678436378633875982525709746718941113790296530053657723541176915906277766560552435019220909723965064051805029984442602691925284255284503469096960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5000414111605839218189316937991262854873359470556895148265026828861770588457953138883280276217509610454861982532025902514992221301345962642127642251734548480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (50316490596831060202302698680831533763547371593387311551835648360627197685076874915361702577404796942861683597672568746530498646695270468961667 : Int) * (5000414111605839218189316937991262854873359470556895148265026828861770588457953138883280276217509610454861982532025902514992221301345962642127642251734548480 : Int) = (50316490596831060202302698680831533763547371593387311551835648360627197685076874915361702577404796942861683597672568746530498646695270468961667 : Int) * 1 * 10000828223211678436378633875982525709746718941113790296530053657723541176915906277766560552435019220909723965064051805029984442602691925284255284503469096960 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogP6) / ((1 : Rat) - (q11EdgeS000G008082P05LogY ^ 2)))) = N3.frac (50316490596831060202302698680831533763547371593387311551835648360627197685076874915361702577404796942861683597672568746530498646695270468961667) (5000414111605839218189316937991262854873359470556895148265026828861770588457953138883280276217509610454861982532025902514992221301345962642127642251734548480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G008082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G008082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G008082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G008082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1289219187431 : Int) * 549755813888 - (644609593715 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G008082P05LogUp - q11EdgeS000G008082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1289219187430 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (644609593715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1289219187430 : Int) = (1 : Int) * 1099511627776 * (644609593715 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G008082P05LogUp - q11EdgeS000G008082P05LogDown) / q11EdgeS000G008082P05LogDown) = N3.frac (1) (1289219187430) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2716252319891671278313675248499246467639428335689912091856606133764716099358727447796238818284278951586001682417092436308855941444315595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (5000414111605839218189316937991262854873359470556895148265026828861770588457953138883280276217509610454861982532025902514992221301345962642127642251734548480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (385031886593649619800577404225327239825248679232880926416407065822356335311262391694012581268748240005024372654965994493654401040203639123443828453383560232960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((432347640763498571341326638675524903925411669845395811325928737660824988468492385382363573204918398730365210619319249347407821741380872 : Int) * 5000414111605839218189316937991262854873359470556895148265026828861770588457953138883280276217509610454861982532025902514992221301345962642127642251734548480 - (50316490596831060202302698680831533763547371593387311551835648360627197685076874915361702577404796942861683597672568746530498646695270468961667 : Int) * 2716252319891671278313675248499246467639428335689912091856606133764716099358727447796238818284278951586001682417092436308855941444315595) * (385031886593649619800577404225327239825248679232880926416407065822356335311262391694012581268748240005024372654965994493654401040203639123443828453383560232960 : Int) = (61285774730276837208915476823806009513390641145161242316093649993358206766941335763675241219788234328870627484476503565298090526691516809241062473902572246937 : Int) * 2716252319891671278313675248499246467639428335689912091856606133764716099358727447796238818284278951586001682417092436308855941444315595 * 5000414111605839218189316937991262854873359470556895148265026828861770588457953138883280276217509610454861982532025902514992221301345962642127642251734548480 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogP6) / ((1 : Rat) - (q11EdgeS000G008082P05LogY ^ 2))))) = N3.frac (61285774730276837208915476823806009513390641145161242316093649993358206766941335763675241219788234328870627484476503565298090526691516809241062473902572246937) (385031886593649619800577404225327239825248679232880926416407065822356335311262391694012581268748240005024372654965994493654401040203639123443828453383560232960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G008082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (385031886593649619800577404225327239825248679232880926416407065822356335311262391694012581268748240005024372654965994493654401040203639123443828453383560232960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (36719502124180757503564587042362903578305118487632839814797121603236802607656706971551187636256050110342442765709495019307556251545299446434386105860096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((61285774730276837208915476823806009513390641145161242316093649993358206766941335763675241219788234328870627484476503565298090526691516809241062473902572246937 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 385031886593649619800577404225327239825248679232880926416407065822356335311262391694012581268748240005024372654965994493654401040203639123443828453383560232960) * (36719502124180757503564587042362903578305118487632839814797121603236802607656706971551187636256050110342442765709495019307556251545299446434386105860096000000000000000000000 : Int) = (31296686301073234172425294632037200433698177380197969097084026903414873600044411519845057271263239347757010355322155535257474333826081059161611311000376669189671826174339657 : Int) * 385031886593649619800577404225327239825248679232880926416407065822356335311262391694012581268748240005024372654965994493654401040203639123443828453383560232960 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogP6) / ((1 : Rat) - (q11EdgeS000G008082P05LogY ^ 2))))) + ((q11EdgeS000G008082P05LogK : Rat) * L2.lo)) = N3.frac (31296686301073234172425294632037200433698177380197969097084026903414873600044411519845057271263239347757010355322155535257474333826081059161611311000376669189671826174339657) (36719502124180757503564587042362903578305118487632839814797121603236802607656706971551187636256050110342442765709495019307556251545299446434386105860096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2716252319891671278313675248499246467639428335689912091856606133764716099358727447796238818284278951586001682417092436308855941444315595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (5000414111605839218189316937991262854873359470556895148265026828861770588457953138883280276217509610454861982532025902514992221301345962642127642251734548480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (77006377318729923960115480845065447965049735846576185283281413164471267062252478338802516253749648001004874530993198898730880208040727824688765690676712046592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((432347640763498571341326638675524903925411669845395811325928737660824988468492385382363573204918398730365210619319249347407821741380872 : Int) * 5000414111605839218189316937991262854873359470556895148265026828861770588457953138883280276217509610454861982532025902514992221301345962642127642251734548480 + (50316490596831060202302698680831533763547371593387311551835648360627197685076874915361702577404796942861683597672568746530498646695270468961667 : Int) * 2716252319891671278313675248499246467639428335689912091856606133764716099358727447796238818284278951586001682417092436308855941444315595) * (77006377318729923960115480845065447965049735846576185283281413164471267062252478338802516253749648001004874530993198898730880208040727824688765690676712046592 : Int) = (12257154946056917189693477761415432825797497840272165722263806327867437891357774470423748611705040006213509564641140852914426420455696501206530709110958468731 : Int) * 2716252319891671278313675248499246467639428335689912091856606133764716099358727447796238818284278951586001682417092436308855941444315595 * 5000414111605839218189316937991262854873359470556895148265026828861770588457953138883280276217509610454861982532025902514992221301345962642127642251734548480 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogP6) / ((1 : Rat) - (q11EdgeS000G008082P05LogY ^ 2))))) = N3.frac (12257154946056917189693477761415432825797497840272165722263806327867437891357774470423748611705040006213509564641140852914426420455696501206530709110958468731) (77006377318729923960115480845065447965049735846576185283281413164471267062252478338802516253749648001004874530993198898730880208040727824688765690676712046592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (77006377318729923960115480845065447965049735846576185283281413164471267062252478338802516253749648001004874530993198898730880208040727824688765690676712046592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1289219187430 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (385031886593649619800577404225327239825248679232880926416407065822356335311262391694012581268748240005024372654965994493654401040203639123443828453383560232960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((12257154946056917189693477761415432825797497840272165722263806327867437891357774470423748611705040006213509564641140852914426420455696501206530709110958468731 : Int) * 1289219187430 + (1 : Int) * 77006377318729923960115480845065447965049735846576185283281413164471267062252478338802516253749648001004874530993198898730880208040727824688765690676712046592) * (385031886593649619800577404225327239825248679232880926416407065822356335311262391694012581268748240005024372654965994493654401040203639123443828453383560232960 : Int) = (61285774730583241049436831582197541709067333979835193207080283019347149681200327251458785835113037291773766445362582205241121292559583286158826383586863540327 : Int) * 77006377318729923960115480845065447965049735846576185283281413164471267062252478338802516253749648001004874530993198898730880208040727824688765690676712046592 * 1289219187430 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogP6) / ((1 : Rat) - (q11EdgeS000G008082P05LogY ^ 2))))) + ((q11EdgeS000G008082P05LogUp - q11EdgeS000G008082P05LogDown) / q11EdgeS000G008082P05LogDown)) = N3.frac (61285774730583241049436831582197541709067333979835193207080283019347149681200327251458785835113037291773766445362582205241121292559583286158826383586863540327) (385031886593649619800577404225327239825248679232880926416407065822356335311262391694012581268748240005024372654965994493654401040203639123443828453383560232960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G008082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (385031886593649619800577404225327239825248679232880926416407065822356335311262391694012581268748240005024372654965994493654401040203639123443828453383560232960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (36719502124180757503564587042362903578305118487632839814797121603236802607656706971551187636256050110342442765709495019307556251545299446434386105860096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((61285774730583241049436831582197541709067333979835193207080283019347149681200327251458785835113037291773766445362582205241121292559583286158826383586863540327 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 385031886593649619800577404225327239825248679232880926416407065822356335311262391694012581268748240005024372654965994493654401040203639123443828453383560232960) * (36719502124180757503564587042362903578305118487632839814797121603236802607656706971551187636256050110342442765709495019307556251545299446434386105860096000000000000000000000 : Int) = (31296686301102455119777359398442800200951792782314675766968888058469139942271908482736245029769639013074274105603949785740801735800094623406016896358471354983876903198168503 : Int) * 385031886593649619800577404225327239825248679232880926416407065822356335311262391694012581268748240005024372654965994493654401040203639123443828453383560232960 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogP6) / ((1 : Rat) - (q11EdgeS000G008082P05LogY ^ 2))))) + ((q11EdgeS000G008082P05LogUp - q11EdgeS000G008082P05LogDown) / q11EdgeS000G008082P05LogDown)) + ((q11EdgeS000G008082P05LogK : Rat) * L2.hi)) = N3.frac (31296686301102455119777359398442800200951792782314675766968888058469139942271908482736245029769639013074274105603949785740801735800094623406016896358471354983876903198168503) (36719502124180757503564587042362903578305118487632839814797121603236802607656706971551187636256050110342442765709495019307556251545299446434386105860096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (36719502124180757503564587042362903578305118487632839814797121603236802607656706971551187636256050110342442765709495019307556251545299446434386105860096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (937133362606 : Int) * 36719502124180757503564587042362903578305118487632839814797121603236802607656706971551187636256050110342442765709495019307556251545299446434386105860096000000000000000000000 ≤ (31296686301073234172425294632037200433698177380197969097084026903414873600044411519845057271263239347757010355322155535257474333826081059161611311000376669189671826174339657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36199058432416468316293205750630656209231830310418551891473803628920969738277798217104042726152263106113678662095080340512349471458782079039880215898960484194719029979512832 rfl
  have hInt114 : (31296686301073234172425294632037200433698177380197969097084026903414873600044411519845057271263239347757010355322155535257474333826081059161611311000376669189671826174339657 : Int) * 1099511627776 < ((937133362606 : Int)+1) * 36719502124180757503564587042362903578305118487632839814797121603236802607656706971551187636256050110342442765709495019307556251545299446434386105860096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 520443691764289187271381291732247369073288177214287923323317974315832869378908754447144910103787004228764103614414678795206780086517367394505889961135515805280970020487167 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogP6) / ((1 : Rat) - (q11EdgeS000G008082P05LogY ^ 2))))) + ((q11EdgeS000G008082P05LogK : Rat) * L2.lo))) = N3.frac (937133362606) 1099511627776 := root129_rdn_cert (937133362606 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (36719502124180757503564587042362903578305118487632839814797121603236802607656706971551187636256050110342442765709495019307556251545299446434386105860096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((937133362608 : Int)-1) * 36719502124180757503564587042362903578305118487632839814797121603236802607656706971551187636256050110342442765709495019307556251545299446434386105860096000000000000000000000 < (31296686301102455119777359398442800200951792782314675766968888058469139942271908482736245029769639013074274105603949785740801735800094623406016896358471354983876903198168503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31608327696461239077926819442857164433331658352205679170144597581688838505207210766969141616102490542425210943226771814397522894183419291230293945560552070628231035463139327 rfl
  have hInt118 : (31296686301102455119777359398442800200951792782314675766968888058469139942271908482736245029769639013074274105603949785740801735800094623406016896358471354983876903198168503 : Int) * 1099511627776 ≤ (937133362608 : Int) * 36719502124180757503564587042362903578305118487632839814797121603236802607656706971551187636256050110342442765709495019307556251545299446434386105860096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5111174427719518425637767599505739144973460135427160644652524021547964102449496204582046020153559567917231822482723204910033357361880155204092160299543929371768964536860672 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogP6) / ((1 : Rat) - (q11EdgeS000G008082P05LogY ^ 2))))) + ((q11EdgeS000G008082P05LogUp - q11EdgeS000G008082P05LogDown) / q11EdgeS000G008082P05LogDown)) + ((q11EdgeS000G008082P05LogK : Rat) * L2.hi))) = N3.frac (937133362608) 1099511627776 := root129_rup_cert (937133362608 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G008082P05LogPositive.lo = N3.frac (468566681303) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G008082P05LogPositive.hi = N3.frac (58570835163) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (937133362606 : Int) * 549755813888 = (468566681303 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogP6) / ((1 : Rat) - (q11EdgeS000G008082P05LogY ^ 2))))) + ((q11EdgeS000G008082P05LogK : Rat) * L2.lo))) = q11EdgeS000G008082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (937133362608 : Int) * 68719476736 = (58570835163 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082P05LogY * q11EdgeS000G008082P05LogP6) / ((1 : Rat) - (q11EdgeS000G008082P05LogY ^ 2))))) + ((q11EdgeS000G008082P05LogUp - q11EdgeS000G008082P05LogDown) / q11EdgeS000G008082P05LogDown)) + ((q11EdgeS000G008082P05LogK : Rat) * L2.hi))) = q11EdgeS000G008082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G008082P05LogValue : QI := ⟨((468566681303 : Rat) / 549755813888), ((58570835163 : Rat) / 68719476736)⟩
theorem q11EdgeS000G008082P05LogValue_exact : logI q11EdgeS000G008082P05LogArgument = q11EdgeS000G008082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G008082P05LogArgument q11EdgeS000G008082P05LogK q11EdgeS000G008082P05LogPositive q11EdgeS000G008082P05LogValue q11EdgeS000G008082P05LogK_exact q11EdgeS000G008082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P05LogArgument = N3.frac (14657971220976780855216383201520152207417129) (6250531311587189193220491679820829006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6250531311587189193220491679820829006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250531311587189193220491679820829006249999 rfl
  have hInt7 : (0 : Int) * 6250531311587189193220491679820829006250000 < (14657971220976780855216383201520152207417129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14657971220976780855216383201520152207417128 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G008082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082P05LogPositive.lo = N3.frac (468566681303) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G008082P05LogPositive.hi = N3.frac (58570835163) (68719476736) := rfl
  have hBridge11 : q11EdgeS000G008082P05LogValue.lo = N3.frac (468566681303) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G008082P05LogValue.hi = N3.frac (58570835163) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (468566681303 : Int) * 549755813888 = (468566681303 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G008082P05LogPositive.lo = q11EdgeS000G008082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (58570835163 : Int) * 68719476736 = (58570835163 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS000G008082P05LogPositive.hi = q11EdgeS000G008082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G008082P05AtanMagnitude : Rat := ((3828391062187310412877 : Rat) / 37324200475000000000)
def q11EdgeS000G008082P05AtanReduced : Rat := ((37324200475000000000 : Rat) / 3828391062187310412877)
def q11EdgeS000G008082P05AtanRatio : Rat := ((37324200475000000000 : Rat) / 3828391062187310412877)
def q11EdgeS000G008082P05AtanDown : Rat := ((334984003 : Rat) / 34359738368)
def q11EdgeS000G008082P05AtanUp : Rat := ((10719488097 : Rat) / 1099511627776)
def q11EdgeS000G008082P05AtanIndex : Nat := 0
theorem q11EdgeS000G008082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G008082P05AtanArgument = q11EdgeS000G008082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G008082P05AtanArgument = N3.frac (3828391062187310412877) (37324200475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37324200475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37324200474999999999 rfl
  have hInt5 : (0 : Int) * 37324200475000000000 ≤ (3828391062187310412877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828391062187310412877 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G008082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G008082P05AtanMagnitude = N3.frac (3828391062187310412877) (37324200475000000000) := rfl
  have hInt8 : (37324200475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37324200475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3828391062187310412877 : Int) * 37324200475000000000 = (3828391062187310412877 : Int) * 37324200475000000000 := rfl
  have hBridge11 : q11EdgeS000G008082P05AtanArgument = q11EdgeS000G008082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G008082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G008082P05AtanMagnitude = q11EdgeS000G008082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G008082P05AtanMagnitude = N3.frac (3828391062187310412877) (37324200475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37324200475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37324200474999999999 rfl
  have hInt5 : (1 : Int) * 37324200475000000000 < (3828391062187310412877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3791066861712310412876 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G008082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (37324200475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3828391062187310412877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3828391062187310412877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 37324200475000000000 * (3828391062187310412877 : Int) = (37324200475000000000 : Int) * 1 * (3828391062187310412877 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G008082P05AtanMagnitude) = N3.frac (37324200475000000000) (3828391062187310412877) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G008082P05AtanReduced = N3.frac (37324200475000000000) (3828391062187310412877) := rfl
  have hInt14 : (3828391062187310412877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3828391062187310412877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (37324200475000000000 : Int) * 3828391062187310412877 = (37324200475000000000 : Int) * 3828391062187310412877 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G008082P05AtanMagnitude) = q11EdgeS000G008082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G008082P05AtanIndex_exact : atIdx q11EdgeS000G008082P05AtanReduced = q11EdgeS000G008082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G008082P05AtanReduced = N3.frac (37324200475000000000) (3828391062187310412877) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3828391062187310412877 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3828391062187310412876 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (37324200475000000000 : Int) * 8 < (1 : Int) * 3828391062187310412877 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3529797458387310412876 rfl
  have hBridge13 : q11EdgeS000G008082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G008082P05AtanIndex]
theorem q11EdgeS000G008082P05AtanRatio_exact : (q11EdgeS000G008082P05AtanReduced - (q11EdgeS000G008082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G008082P05AtanReduced * ((q11EdgeS000G008082P05AtanIndex : Rat) / 4)) = q11EdgeS000G008082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G008082P05AtanReduced = N3.frac (37324200475000000000) (3828391062187310412877) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G008082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G008082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G008082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G008082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3828391062187310412877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3828391062187310412877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((37324200475000000000 : Int) * 1 - (0 : Int) * 3828391062187310412877) * (3828391062187310412877 : Int) = (37324200475000000000 : Int) * 3828391062187310412877 * 1 := rfl
  have hBridge16 : (q11EdgeS000G008082P05AtanReduced - ((q11EdgeS000G008082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (37324200475000000000) (3828391062187310412877) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3828391062187310412877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37324200475000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3828391062187310412877 * 1 := rfl
  have hBridge22 : (q11EdgeS000G008082P05AtanReduced * ((q11EdgeS000G008082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G008082P05AtanReduced * ((q11EdgeS000G008082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3828391062187310412877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3828391062187310412877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37324200475000000000 : Int) * 1 * (3828391062187310412877 : Int) = (37324200475000000000 : Int) * 3828391062187310412877 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082P05AtanReduced - ((q11EdgeS000G008082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082P05AtanReduced * ((q11EdgeS000G008082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37324200475000000000) (3828391062187310412877) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G008082P05AtanRatio = N3.frac (37324200475000000000) (3828391062187310412877) := rfl
  have hInt35 : (3828391062187310412877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3828391062187310412877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37324200475000000000 : Int) * 3828391062187310412877 = (37324200475000000000 : Int) * 3828391062187310412877 := rfl
  have hBridge38 : ((q11EdgeS000G008082P05AtanReduced - ((q11EdgeS000G008082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082P05AtanReduced * ((q11EdgeS000G008082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G008082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G008082P05AtanDown_exact : rdn q11EdgeS000G008082P05AtanRatio = q11EdgeS000G008082P05AtanDown := by
  have hBridge1 : q11EdgeS000G008082P05AtanRatio = N3.frac (37324200475000000000) (3828391062187310412877) := rfl
  have hInt2 : 0 < (3828391062187310412877 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10719488096 : Int) * 3828391062187310412877 ≤ (37324200475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1755332700508153387808 rfl
  have hInt4 : (37324200475000000000 : Int) * 1099511627776 < ((10719488096 : Int)+1) * 3828391062187310412877 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2073058361679157025068 rfl
  have hBridge5 : (rdn q11EdgeS000G008082P05AtanRatio) = N3.frac (10719488096) 1099511627776 := root129_rdn_cert (10719488096 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082P05AtanDown = N3.frac (334984003) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10719488096 : Int) * 34359738368 = (334984003 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G008082P05AtanRatio) = q11EdgeS000G008082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G008082P05AtanUp_exact : rup q11EdgeS000G008082P05AtanRatio = q11EdgeS000G008082P05AtanUp := by
  have hBridge1 : q11EdgeS000G008082P05AtanRatio = N3.frac (37324200475000000000) (3828391062187310412877) := rfl
  have hInt2 : 0 < (3828391062187310412877 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10719488097 : Int)-1) * 3828391062187310412877 < (37324200475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1755332700508153387807 rfl
  have hInt4 : (37324200475000000000 : Int) * 1099511627776 ≤ (10719488097 : Int) * 3828391062187310412877 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2073058361679157025069 rfl
  have hBridge5 : (rup q11EdgeS000G008082P05AtanRatio) = N3.frac (10719488097) 1099511627776 := root129_rup_cert (10719488097 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082P05AtanUp = N3.frac (10719488097) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10719488097 : Int) * 1099511627776 = (10719488097 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G008082P05AtanRatio) = q11EdgeS000G008082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G008082P05AtanH0 : Rat := ((7946720934313056753367157878720642310705637042455966415034211977295707647622357824095625227583088158847964557 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS000G008082P05AtanH1 : Rat := ((2243654617372480329783867753355732520014988216241677772771652607588261842899936940471067 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS000G008082P05AtanH2 : Rat := ((1140257244024857331736508952309978643432123297374849041376516799357 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS000G008082P05AtanH3 : Rat := ((137975660807621743048424452966756593470330095 : Rat) / (693 * 2 ^ 140))
def q11EdgeS000G008082P05AtanH4 : Rat := ((12985497899351131201583 : Rat) / (99 * 2 ^ 70))
def q11EdgeS000G008082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082P05AtanP1 : Rat := ((112214282265904009 : Rat) / (1 * 2 ^ 70))
def q11EdgeS000G008082P05AtanP2 : Rat := ((12592045144451978972418018002272081 : Rat) / (1 * 2 ^ 140))
def q11EdgeS000G008082P05AtanP3 : Rat := ((1413007308144540389287751010737687348699159446672729 : Rat) / (1 * 2 ^ 210))
def q11EdgeS000G008082P05AtanP4 : Rat := ((158559600919916659985857112038737524523712924719585005516078352070561 : Rat) / (1 * 2 ^ 280))
def q11EdgeS000G008082P05AtanP5 : Rat := ((17792651813596621050197013818149776893148308891119364980005625516353563725877620779049 : Rat) / (1 * 2 ^ 350))
def q11EdgeS000G008082P05AtanP6 : Rat := ((1996589652869880116750406110248931996599250840074875683246259268996195078991709691737100586348832307441 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS000G008082P05AtanH6_exact : hsum (-q11EdgeS000G008082P05AtanDown ^ 2) 6 0 = q11EdgeS000G008082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G008082P05AtanDown = N3.frac (334984003) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (334984003 : Int) * (334984003 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (112214282265904009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P05AtanDown ^ 2) = (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) := pow_two q11EdgeS000G008082P05AtanDown
  have hBridge8 : (q11EdgeS000G008082P05AtanDown ^ 2) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P05AtanDown ^ 2)) = N3.frac (-112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G008082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G008082P05AtanH5_exact : hsum (-q11EdgeS000G008082P05AtanDown ^ 2) 5 1 = q11EdgeS000G008082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G008082P05AtanDown = N3.frac (334984003) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (334984003 : Int) * (334984003 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (112214282265904009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P05AtanDown ^ 2) = (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) := pow_two q11EdgeS000G008082P05AtanDown
  have hBridge8 : (q11EdgeS000G008082P05AtanDown ^ 2) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P05AtanDown ^ 2)) = N3.frac (-112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-112214282265904009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P05AtanDown ^ 2)) * q11EdgeS000G008082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082P05AtanDown ^ 2)) * q11EdgeS000G008082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082P05AtanDown ^ 2)) * q11EdgeS000G008082P05AtanH6)) = q11EdgeS000G008082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P05AtanDown ^ 2) 5 0 q11EdgeS000G008082P05AtanH6 q11EdgeS000G008082P05AtanH5 q11EdgeS000G008082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f531e965105541c2 : q11EdgeS000G008082P05AtanH4 = N3.frac (12985497899351131201583) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS000G008082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P05AtanH4_exact : hsum (-q11EdgeS000G008082P05AtanDown ^ 2) 4 2 = q11EdgeS000G008082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G008082P05AtanDown = N3.frac (334984003) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (334984003 : Int) * (334984003 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (112214282265904009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P05AtanDown ^ 2) = (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) := pow_two q11EdgeS000G008082P05AtanDown
  have hBridge8 : (q11EdgeS000G008082P05AtanDown ^ 2) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P05AtanDown ^ 2)) = N3.frac (-112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P05AtanH4 = N3.frac (12985497899351131201583) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_f531e965105541c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-112214282265904009 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-112214282265904009 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P05AtanDown ^ 2)) * q11EdgeS000G008082P05AtanH5) = N3.frac (-112214282265904009) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-112214282265904009 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12985497899351131201583 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082P05AtanDown ^ 2)) * q11EdgeS000G008082P05AtanH5)) = N3.frac (12985497899351131201583) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12985497899351131201583 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12985497899351131201583 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082P05AtanDown ^ 2)) * q11EdgeS000G008082P05AtanH5)) = q11EdgeS000G008082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P05AtanDown ^ 2) 4 1 q11EdgeS000G008082P05AtanH5 q11EdgeS000G008082P05AtanH4 q11EdgeS000G008082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_266f0c8222f5772e : q11EdgeS000G008082P05AtanH3 = N3.frac (137975660807621743048424452966756593470330095) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS000G008082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P05AtanH3_exact : hsum (-q11EdgeS000G008082P05AtanDown ^ 2) 3 3 = q11EdgeS000G008082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G008082P05AtanDown = N3.frac (334984003) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (334984003 : Int) * (334984003 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (112214282265904009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P05AtanDown ^ 2) = (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) := pow_two q11EdgeS000G008082P05AtanDown
  have hBridge8 : (q11EdgeS000G008082P05AtanDown ^ 2) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P05AtanDown ^ 2)) = N3.frac (-112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P05AtanH3 = N3.frac (137975660807621743048424452966756593470330095) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_266f0c8222f5772e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P05AtanH4 = N3.frac (12985497899351131201583) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_f531e965105541c2
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-112214282265904009 : Int) * (12985497899351131201583 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-1457158326641091403971977893591906846247 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P05AtanDown ^ 2)) * q11EdgeS000G008082P05AtanH4) = N3.frac (-1457158326641091403971977893591906846247) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-1457158326641091403971977893591906846247 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137975660807621743048424452966756593470330095 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082P05AtanDown ^ 2)) * q11EdgeS000G008082P05AtanH4)) = N3.frac (137975660807621743048424452966756593470330095) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137975660807621743048424452966756593470330095 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137975660807621743048424452966756593470330095 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082P05AtanDown ^ 2)) * q11EdgeS000G008082P05AtanH4)) = q11EdgeS000G008082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P05AtanDown ^ 2) 3 2 q11EdgeS000G008082P05AtanH4 q11EdgeS000G008082P05AtanH3 q11EdgeS000G008082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4366b404aa746bce : q11EdgeS000G008082P05AtanH2 = N3.frac (1140257244024857331736508952309978643432123297374849041376516799357) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS000G008082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P05AtanH2_exact : hsum (-q11EdgeS000G008082P05AtanDown ^ 2) 2 4 = q11EdgeS000G008082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G008082P05AtanDown = N3.frac (334984003) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (334984003 : Int) * (334984003 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (112214282265904009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P05AtanDown ^ 2) = (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) := pow_two q11EdgeS000G008082P05AtanDown
  have hBridge8 : (q11EdgeS000G008082P05AtanDown ^ 2) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P05AtanDown ^ 2)) = N3.frac (-112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P05AtanH2 = N3.frac (1140257244024857331736508952309978643432123297374849041376516799357) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_4366b404aa746bce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P05AtanH3 = N3.frac (137975660807621743048424452966756593470330095) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_266f0c8222f5772e
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-112214282265904009 : Int) * (137975660807621743048424452966756593470330095 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-15482839747691095376938240453051304182531501844360784813850855 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P05AtanDown ^ 2)) * q11EdgeS000G008082P05AtanH3) = N3.frac (-15482839747691095376938240453051304182531501844360784813850855) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-15482839747691095376938240453051304182531501844360784813850855 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1140257244024857331736508952309978643432123297374849041376516799357 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082P05AtanDown ^ 2)) * q11EdgeS000G008082P05AtanH3)) = N3.frac (1140257244024857331736508952309978643432123297374849041376516799357) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1140257244024857331736508952309978643432123297374849041376516799357 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1140257244024857331736508952309978643432123297374849041376516799357 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082P05AtanDown ^ 2)) * q11EdgeS000G008082P05AtanH3)) = q11EdgeS000G008082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P05AtanDown ^ 2) 2 3 q11EdgeS000G008082P05AtanH3 q11EdgeS000G008082P05AtanH2 q11EdgeS000G008082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ff8d3a667e658bb6 : q11EdgeS000G008082P05AtanH1 = N3.frac (2243654617372480329783867753355732520014988216241677772771652607588261842899936940471067) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS000G008082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P05AtanH1_exact : hsum (-q11EdgeS000G008082P05AtanDown ^ 2) 1 5 = q11EdgeS000G008082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G008082P05AtanDown = N3.frac (334984003) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (334984003 : Int) * (334984003 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (112214282265904009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P05AtanDown ^ 2) = (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) := pow_two q11EdgeS000G008082P05AtanDown
  have hBridge8 : (q11EdgeS000G008082P05AtanDown ^ 2) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P05AtanDown ^ 2)) = N3.frac (-112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P05AtanH1 = N3.frac (2243654617372480329783867753355732520014988216241677772771652607588261842899936940471067) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_ff8d3a667e658bb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P05AtanH2 = N3.frac (1140257244024857331736508952309978643432123297374849041376516799357) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_4366b404aa746bce
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-112214282265904009 : Int) * (1140257244024857331736508952309978643432123297374849041376516799357 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-127953148236747128110749025431817156991682863543374274190725660172606512078874922213 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P05AtanDown ^ 2)) * q11EdgeS000G008082P05AtanH2) = N3.frac (-127953148236747128110749025431817156991682863543374274190725660172606512078874922213) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-127953148236747128110749025431817156991682863543374274190725660172606512078874922213 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2243654617372480329783867753355732520014988216241677772771652607588261842899936940471067 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082P05AtanDown ^ 2)) * q11EdgeS000G008082P05AtanH2)) = N3.frac (2243654617372480329783867753355732520014988216241677772771652607588261842899936940471067) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2243654617372480329783867753355732520014988216241677772771652607588261842899936940471067 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2243654617372480329783867753355732520014988216241677772771652607588261842899936940471067 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082P05AtanDown ^ 2)) * q11EdgeS000G008082P05AtanH2)) = q11EdgeS000G008082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P05AtanDown ^ 2) 1 4 q11EdgeS000G008082P05AtanH2 q11EdgeS000G008082P05AtanH1 q11EdgeS000G008082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_999e70bc031a9f69 : q11EdgeS000G008082P05AtanH0 = N3.frac (7946720934313056753367157878720642310705637042455966415034211977295707647622357824095625227583088158847964557) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS000G008082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P05AtanH0_exact : hsum (-q11EdgeS000G008082P05AtanDown ^ 2) 0 6 = q11EdgeS000G008082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G008082P05AtanDown = N3.frac (334984003) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (334984003 : Int) * (334984003 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (112214282265904009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P05AtanDown ^ 2) = (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) := pow_two q11EdgeS000G008082P05AtanDown
  have hBridge8 : (q11EdgeS000G008082P05AtanDown ^ 2) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P05AtanDown ^ 2)) = N3.frac (-112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P05AtanH0 = N3.frac (7946720934313056753367157878720642310705637042455966415034211977295707647622357824095625227583088158847964557) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_999e70bc031a9f69
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P05AtanH1 = N3.frac (2243654617372480329783867753355732520014988216241677772771652607588261842899936940471067) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_ff8d3a667e658bb6
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-112214282265904009 : Int) * (2243654617372480329783867753355732520014988216241677772771652607588261842899936940471067 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-251770092541034364336523501088939154460645012127678716533351179980118024242035866989058943497345063807603 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P05AtanDown ^ 2)) * q11EdgeS000G008082P05AtanH1) = N3.frac (-251770092541034364336523501088939154460645012127678716533351179980118024242035866989058943497345063807603) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-251770092541034364336523501088939154460645012127678716533351179980118024242035866989058943497345063807603 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7946720934313056753367157878720642310705637042455966415034211977295707647622357824095625227583088158847964557 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082P05AtanDown ^ 2)) * q11EdgeS000G008082P05AtanH1)) = N3.frac (7946720934313056753367157878720642310705637042455966415034211977295707647622357824095625227583088158847964557) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7946720934313056753367157878720642310705637042455966415034211977295707647622357824095625227583088158847964557 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7946720934313056753367157878720642310705637042455966415034211977295707647622357824095625227583088158847964557 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082P05AtanDown ^ 2)) * q11EdgeS000G008082P05AtanH1)) = q11EdgeS000G008082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P05AtanDown ^ 2) 0 5 q11EdgeS000G008082P05AtanH1 q11EdgeS000G008082P05AtanH0 q11EdgeS000G008082P05AtanH1_exact hBridge33
theorem q11EdgeS000G008082P05AtanP0_exact : (q11EdgeS000G008082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G008082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G008082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7e1a7b3990938191 : q11EdgeS000G008082P05AtanP1 = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS000G008082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P05AtanP1_exact : (q11EdgeS000G008082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G008082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G008082P05AtanP1 = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_7e1a7b3990938191
  have hBridge2 : q11EdgeS000G008082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082P05AtanDown = N3.frac (334984003) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (334984003 : Int) * (334984003 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (112214282265904009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P05AtanDown ^ 2) = (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) := pow_two q11EdgeS000G008082P05AtanDown
  have hBridge10 : (q11EdgeS000G008082P05AtanDown ^ 2) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (112214282265904009 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (112214282265904009 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P05AtanP0 * (q11EdgeS000G008082P05AtanDown ^ 2)) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112214282265904009 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (112214282265904009 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P05AtanP0 * (q11EdgeS000G008082P05AtanDown ^ 2)) = q11EdgeS000G008082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P05AtanDown ^ 2) 0 q11EdgeS000G008082P05AtanP0 q11EdgeS000G008082P05AtanP1 q11EdgeS000G008082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9a637d031fd3553c : q11EdgeS000G008082P05AtanP2 = N3.frac (12592045144451978972418018002272081) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS000G008082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P05AtanP2_exact : (q11EdgeS000G008082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G008082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G008082P05AtanP2 = N3.frac (12592045144451978972418018002272081) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_9a637d031fd3553c
  have hBridge2 : q11EdgeS000G008082P05AtanP1 = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_7e1a7b3990938191
  have hBridge3 : q11EdgeS000G008082P05AtanDown = N3.frac (334984003) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (334984003 : Int) * (334984003 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (112214282265904009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P05AtanDown ^ 2) = (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) := pow_two q11EdgeS000G008082P05AtanDown
  have hBridge10 : (q11EdgeS000G008082P05AtanDown ^ 2) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112214282265904009 : Int) * (112214282265904009 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (12592045144451978972418018002272081 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P05AtanP1 * (q11EdgeS000G008082P05AtanDown ^ 2)) = N3.frac (12592045144451978972418018002272081) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12592045144451978972418018002272081 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (12592045144451978972418018002272081 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P05AtanP1 * (q11EdgeS000G008082P05AtanDown ^ 2)) = q11EdgeS000G008082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P05AtanDown ^ 2) 1 q11EdgeS000G008082P05AtanP1 q11EdgeS000G008082P05AtanP2 q11EdgeS000G008082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_95b3cf79aa95f794 : q11EdgeS000G008082P05AtanP3 = N3.frac (1413007308144540389287751010737687348699159446672729) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS000G008082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P05AtanP3_exact : (q11EdgeS000G008082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G008082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G008082P05AtanP3 = N3.frac (1413007308144540389287751010737687348699159446672729) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_95b3cf79aa95f794
  have hBridge2 : q11EdgeS000G008082P05AtanP2 = N3.frac (12592045144451978972418018002272081) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_9a637d031fd3553c
  have hBridge3 : q11EdgeS000G008082P05AtanDown = N3.frac (334984003) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (334984003 : Int) * (334984003 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (112214282265904009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P05AtanDown ^ 2) = (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) := pow_two q11EdgeS000G008082P05AtanDown
  have hBridge10 : (q11EdgeS000G008082P05AtanDown ^ 2) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12592045144451978972418018002272081 : Int) * (112214282265904009 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (1413007308144540389287751010737687348699159446672729 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P05AtanP2 * (q11EdgeS000G008082P05AtanDown ^ 2)) = N3.frac (1413007308144540389287751010737687348699159446672729) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1413007308144540389287751010737687348699159446672729 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (1413007308144540389287751010737687348699159446672729 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P05AtanP2 * (q11EdgeS000G008082P05AtanDown ^ 2)) = q11EdgeS000G008082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P05AtanDown ^ 2) 2 q11EdgeS000G008082P05AtanP2 q11EdgeS000G008082P05AtanP3 q11EdgeS000G008082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f340014f71a0db22 : q11EdgeS000G008082P05AtanP4 = N3.frac (158559600919916659985857112038737524523712924719585005516078352070561) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS000G008082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P05AtanP4_exact : (q11EdgeS000G008082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G008082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G008082P05AtanP4 = N3.frac (158559600919916659985857112038737524523712924719585005516078352070561) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_f340014f71a0db22
  have hBridge2 : q11EdgeS000G008082P05AtanP3 = N3.frac (1413007308144540389287751010737687348699159446672729) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_95b3cf79aa95f794
  have hBridge3 : q11EdgeS000G008082P05AtanDown = N3.frac (334984003) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (334984003 : Int) * (334984003 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (112214282265904009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P05AtanDown ^ 2) = (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) := pow_two q11EdgeS000G008082P05AtanDown
  have hBridge10 : (q11EdgeS000G008082P05AtanDown ^ 2) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1413007308144540389287751010737687348699159446672729 : Int) * (112214282265904009 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (158559600919916659985857112038737524523712924719585005516078352070561 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P05AtanP3 * (q11EdgeS000G008082P05AtanDown ^ 2)) = N3.frac (158559600919916659985857112038737524523712924719585005516078352070561) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (158559600919916659985857112038737524523712924719585005516078352070561 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (158559600919916659985857112038737524523712924719585005516078352070561 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P05AtanP3 * (q11EdgeS000G008082P05AtanDown ^ 2)) = q11EdgeS000G008082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P05AtanDown ^ 2) 3 q11EdgeS000G008082P05AtanP3 q11EdgeS000G008082P05AtanP4 q11EdgeS000G008082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8dcf7d3cc622cb4c : q11EdgeS000G008082P05AtanP5 = N3.frac (17792651813596621050197013818149776893148308891119364980005625516353563725877620779049) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS000G008082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P05AtanP5_exact : (q11EdgeS000G008082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G008082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G008082P05AtanP5 = N3.frac (17792651813596621050197013818149776893148308891119364980005625516353563725877620779049) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_8dcf7d3cc622cb4c
  have hBridge2 : q11EdgeS000G008082P05AtanP4 = N3.frac (158559600919916659985857112038737524523712924719585005516078352070561) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_f340014f71a0db22
  have hBridge3 : q11EdgeS000G008082P05AtanDown = N3.frac (334984003) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (334984003 : Int) * (334984003 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (112214282265904009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P05AtanDown ^ 2) = (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) := pow_two q11EdgeS000G008082P05AtanDown
  have hBridge10 : (q11EdgeS000G008082P05AtanDown ^ 2) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (158559600919916659985857112038737524523712924719585005516078352070561 : Int) * (112214282265904009 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (17792651813596621050197013818149776893148308891119364980005625516353563725877620779049 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P05AtanP4 * (q11EdgeS000G008082P05AtanDown ^ 2)) = N3.frac (17792651813596621050197013818149776893148308891119364980005625516353563725877620779049) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17792651813596621050197013818149776893148308891119364980005625516353563725877620779049 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (17792651813596621050197013818149776893148308891119364980005625516353563725877620779049 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P05AtanP4 * (q11EdgeS000G008082P05AtanDown ^ 2)) = q11EdgeS000G008082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P05AtanDown ^ 2) 4 q11EdgeS000G008082P05AtanP4 q11EdgeS000G008082P05AtanP5 q11EdgeS000G008082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5d468a159468cf35 : q11EdgeS000G008082P05AtanP6 = N3.frac (1996589652869880116750406110248931996599250840074875683246259268996195078991709691737100586348832307441) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS000G008082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P05AtanP6_exact : (q11EdgeS000G008082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G008082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G008082P05AtanP6 = N3.frac (1996589652869880116750406110248931996599250840074875683246259268996195078991709691737100586348832307441) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_5d468a159468cf35
  have hBridge2 : q11EdgeS000G008082P05AtanP5 = N3.frac (17792651813596621050197013818149776893148308891119364980005625516353563725877620779049) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_8dcf7d3cc622cb4c
  have hBridge3 : q11EdgeS000G008082P05AtanDown = N3.frac (334984003) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (334984003 : Int) * (334984003 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (112214282265904009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P05AtanDown ^ 2) = (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanDown) := pow_two q11EdgeS000G008082P05AtanDown
  have hBridge10 : (q11EdgeS000G008082P05AtanDown ^ 2) = N3.frac (112214282265904009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17792651813596621050197013818149776893148308891119364980005625516353563725877620779049 : Int) * (112214282265904009 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (1996589652869880116750406110248931996599250840074875683246259268996195078991709691737100586348832307441 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P05AtanP5 * (q11EdgeS000G008082P05AtanDown ^ 2)) = N3.frac (1996589652869880116750406110248931996599250840074875683246259268996195078991709691737100586348832307441) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1996589652869880116750406110248931996599250840074875683246259268996195078991709691737100586348832307441 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (1996589652869880116750406110248931996599250840074875683246259268996195078991709691737100586348832307441 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P05AtanP5 * (q11EdgeS000G008082P05AtanDown ^ 2)) = q11EdgeS000G008082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P05AtanDown ^ 2) 5 q11EdgeS000G008082P05AtanP5 q11EdgeS000G008082P05AtanP6 q11EdgeS000G008082P05AtanP5_exact hBridge19
def q11EdgeS000G008082P05AtanSeries : QI := ⟨((40855927945989880313005468242196101070111609726812114468522034565633610646836183578315266450050628086043292379666734451253429807318244230357 : Rat) / (45045 * 2 ^ 455)), ((40855927949801370375617536639050464545013495576780784513216875849040339425782646894454256355456260981768911499720129697337303491322754923307 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS000G008082P05AtanShifted : QI := ⟨((40855927945989880313005468242196101070111609726812114468522034565633610646836183578315266450050628086043292379666734451253429807318244230357 : Rat) / (45045 * 2 ^ 455)), ((40855927949801370375617536639050464545013495576780784513216875849040339425782646894454256355456260981768911499720129697337303491322754923307 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS000G008082P05AtanPositive : QI := ⟨((124778789521796249832926266227299596396480545732747079057561288113307691999158227633319707405573214576011682331823512394895135895209461144750409859963505601 : Rat) / (859165191650390625 * 2 ^ 455)), ((124778789521868948236924945514481976222094907153241356537966506187007438773358466585389520252988550401888141752654627017486573888581181212410937705793107007 : Rat) / (859165191650390625 * 2 ^ 455))⟩
def q11EdgeS000G008082P05AtanValue : QI := ⟨((214548709711 : Rat) / 137438953472), ((858194838845 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e8a9ebeb94e10b11 : q11EdgeS000G008082P05AtanSeries.lo = N3.frac (40855927945989880313005468242196101070111609726812114468522034565633610646836183578315266450050628086043292379666734451253429807318244230357) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G008082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3af8ade8d066ca7 : q11EdgeS000G008082P05AtanSeries.hi = N3.frac (40855927949801370375617536639050464545013495576780784513216875849040339425782646894454256355456260981768911499720129697337303491322754923307) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G008082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P05AtanSeries_exact : atser q11EdgeS000G008082P05AtanRatio = q11EdgeS000G008082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G008082P05AtanRatio q11EdgeS000G008082P05AtanDown q11EdgeS000G008082P05AtanUp q11EdgeS000G008082P05AtanH0 q11EdgeS000G008082P05AtanP6 q11EdgeS000G008082P05AtanSeries
    q11EdgeS000G008082P05AtanDown_exact q11EdgeS000G008082P05AtanUp_exact q11EdgeS000G008082P05AtanH0_exact q11EdgeS000G008082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P05AtanDown = N3.frac (334984003) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G008082P05AtanUp = N3.frac (10719488097) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G008082P05AtanH0 = N3.frac (7946720934313056753367157878720642310705637042455966415034211977295707647622357824095625227583088158847964557) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_999e70bc031a9f69
  have hBridge7 : q11EdgeS000G008082P05AtanP6 = N3.frac (1996589652869880116750406110248931996599250840074875683246259268996195078991709691737100586348832307441) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_5d468a159468cf35
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (334984003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 334984003 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G008082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (334984003 : Int) * (7946720934313056753367157878720642310705637042455966415034211977295707647622357824095625227583088158847964557 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (2662024389300087806409114274946829279971344051146980580941719710105061262518250856213922393523568886552791035705981671 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanH0) = N3.frac (2662024389300087806409114274946829279971344051146980580941719710105061262518250856213922393523568886552791035705981671) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (334984003 : Int) * (1996589652869880116750406110248931996599250840074875683246259268996195078991709691737100586348832307441 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (668825594266732879639158390686846566695599433209394676101191964704199219329544116351989978028779000722312866323 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanP6) = N3.frac (668825594266732879639158390686846566695599433209394676101191964704199219329544116351989978028779000722312866323) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (668825594266732879639158390686846566695599433209394676101191964704199219329544116351989978028779000722312866323 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (668825594266732879639158390686846566695599433209394676101191964704199219329544116351989978028779000722312866323 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanP6) / (13 : Rat)) = N3.frac (668825594266732879639158390686846566695599433209394676101191964704199219329544116351989978028779000722312866323) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((2662024389300087806409114274946829279971344051146980580941719710105061262518250856213922393523568886552791035705981671 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (668825594266732879639158390686846566695599433209394676101191964704199219329544116351989978028779000722312866323 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (40855927945989880313005468242196101070111609726812114468522034565633610646836183578315266450050628086043292379666734451253429807318244230357 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanH0) - ((q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanP6) / (13 : Rat))) = N3.frac (40855927945989880313005468242196101070111609726812114468522034565633610646836183578315266450050628086043292379666734451253429807318244230357) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((2662024389300087806409114274946829279971344051146980580941719710105061262518250856213922393523568886552791035705981671 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (668825594266732879639158390686846566695599433209394676101191964704199219329544116351989978028779000722312866323 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (40855927945989880313005472877157469338570465626179761928368741766137682787941288959575581850151218039784018698957282190691904812946407848747 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanH0) + ((q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanP6) / (13 : Rat))) = N3.frac (40855927945989880313005472877157469338570465626179761928368741766137682787941288959575581850151218039784018698957282190691904812946407848747) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10719488097 : Int) * 34359738368 - (334984003 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS000G008082P05AtanUp - q11EdgeS000G008082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((40855927945989880313005472877157469338570465626179761928368741766137682787941288959575581850151218039784018698957282190691904812946407848747 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (40855927949801370375617536639050464545013495576780784513216875849040339425782646894454256355456260981768911499720129697337303491322754923307 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanH0) + ((q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G008082P05AtanUp - q11EdgeS000G008082P05AtanDown)) = N3.frac (40855927949801370375617536639050464545013495576780784513216875849040339425782646894454256355456260981768911499720129697337303491322754923307) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G008082P05AtanSeries.lo = N3.frac (40855927945989880313005468242196101070111609726812114468522034565633610646836183578315266450050628086043292379666734451253429807318244230357) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e8a9ebeb94e10b11
  have hBridge52 : q11EdgeS000G008082P05AtanSeries.hi = N3.frac (40855927949801370375617536639050464545013495576780784513216875849040339425782646894454256355456260981768911499720129697337303491322754923307) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f3af8ade8d066ca7
  have hInt53 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (40855927945989880313005468242196101070111609726812114468522034565633610646836183578315266450050628086043292379666734451253429807318244230357 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (40855927945989880313005468242196101070111609726812114468522034565633610646836183578315266450050628086043292379666734451253429807318244230357 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanH0) - ((q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanP6) / (13 : Rat))) = q11EdgeS000G008082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (40855927949801370375617536639050464545013495576780784513216875849040339425782646894454256355456260981768911499720129697337303491322754923307 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (40855927949801370375617536639050464545013495576780784513216875849040339425782646894454256355456260981768911499720129697337303491322754923307 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanH0) + ((q11EdgeS000G008082P05AtanDown * q11EdgeS000G008082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G008082P05AtanUp - q11EdgeS000G008082P05AtanDown)) = q11EdgeS000G008082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dfe40b235fc24230 : q11EdgeS000G008082P05AtanShifted.lo = N3.frac (40855927945989880313005468242196101070111609726812114468522034565633610646836183578315266450050628086043292379666734451253429807318244230357) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G008082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8474b487f9cc24d8 : q11EdgeS000G008082P05AtanShifted.hi = N3.frac (40855927949801370375617536639050464545013495576780784513216875849040339425782646894454256355456260981768911499720129697337303491322754923307) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G008082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P05AtanShifted_exact : atanS q11EdgeS000G008082P05AtanReduced = q11EdgeS000G008082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G008082P05AtanReduced q11EdgeS000G008082P05AtanRatio q11EdgeS000G008082P05AtanIndex q11EdgeS000G008082P05AtanSeries q11EdgeS000G008082P05AtanShifted
    q11EdgeS000G008082P05AtanIndex_exact q11EdgeS000G008082P05AtanRatio_exact q11EdgeS000G008082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P05AtanSeries.lo = N3.frac (40855927945989880313005468242196101070111609726812114468522034565633610646836183578315266450050628086043292379666734451253429807318244230357) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e8a9ebeb94e10b11
  have hBridge5 : q11EdgeS000G008082P05AtanSeries.hi = N3.frac (40855927949801370375617536639050464545013495576780784513216875849040339425782646894454256355456260981768911499720129697337303491322754923307) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f3af8ade8d066ca7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (40855927945989880313005468242196101070111609726812114468522034565633610646836183578315266450050628086043292379666734451253429807318244230357 : Int) * 1) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (40855927945989880313005468242196101070111609726812114468522034565633610646836183578315266450050628086043292379666734451253429807318244230357 : Int) * 1 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G008082P05AtanSeries.lo) = N3.frac (40855927945989880313005468242196101070111609726812114468522034565633610646836183578315266450050628086043292379666734451253429807318244230357) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (40855927949801370375617536639050464545013495576780784513216875849040339425782646894454256355456260981768911499720129697337303491322754923307 : Int) * 1) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (40855927949801370375617536639050464545013495576780784513216875849040339425782646894454256355456260981768911499720129697337303491322754923307 : Int) * 1 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G008082P05AtanSeries.hi) = N3.frac (40855927949801370375617536639050464545013495576780784513216875849040339425782646894454256355456260981768911499720129697337303491322754923307) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G008082P05AtanShifted.lo = N3.frac (40855927945989880313005468242196101070111609726812114468522034565633610646836183578315266450050628086043292379666734451253429807318244230357) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_dfe40b235fc24230
  have hBridge17 : q11EdgeS000G008082P05AtanShifted.hi = N3.frac (40855927949801370375617536639050464545013495576780784513216875849040339425782646894454256355456260981768911499720129697337303491322754923307) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_8474b487f9cc24d8
  have hInt18 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (40855927945989880313005468242196101070111609726812114468522034565633610646836183578315266450050628086043292379666734451253429807318244230357 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (40855927945989880313005468242196101070111609726812114468522034565633610646836183578315266450050628086043292379666734451253429807318244230357 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G008082P05AtanSeries.lo) = q11EdgeS000G008082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (40855927949801370375617536639050464545013495576780784513216875849040339425782646894454256355456260981768911499720129697337303491322754923307 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (40855927949801370375617536639050464545013495576780784513216875849040339425782646894454256355456260981768911499720129697337303491322754923307 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G008082P05AtanSeries.hi) = q11EdgeS000G008082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G008082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_634f1fb229a9f646 : q11EdgeS000G008082P05AtanPositive.lo = N3.frac (124778789521796249832926266227299596396480545732747079057561288113307691999158227633319707405573214576011682331823512394895135895209461144750409859963505601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G008082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_38d640797abec558 : q11EdgeS000G008082P05AtanPositive.hi = N3.frac (124778789521868948236924945514481976222094907153241356537966506187007438773358466585389520252988550401888141752654627017486573888581181212410937705793107007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G008082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P05AtanPositive_exact : atanP q11EdgeS000G008082P05AtanMagnitude = q11EdgeS000G008082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G008082P05AtanMagnitude q11EdgeS000G008082P05AtanReduced q11EdgeS000G008082P05AtanShifted q11EdgeS000G008082P05AtanPositive
    q11EdgeS000G008082P05AtanReduced_exact q11EdgeS000G008082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P05AtanMagnitude = N3.frac (3828391062187310412877) (37324200475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37324200475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37324200474999999999 rfl
  have hInt7 : (1 : Int) * 37324200475000000000 < (3828391062187310412877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3791066861712310412876 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G008082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G008082P05AtanShifted.lo = N3.frac (40855927945989880313005468242196101070111609726812114468522034565633610646836183578315266450050628086043292379666734451253429807318244230357) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_dfe40b235fc24230
  have hBridge24 : q11EdgeS000G008082P05AtanShifted.hi = N3.frac (40855927949801370375617536639050464545013495576780784513216875849040339425782646894454256355456260981768911499720129697337303491322754923307) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_8474b487f9cc24d8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) - (40855927949801370375617536639050464545013495576780784513216875849040339425782646894454256355456260981768911499720129697337303491322754923307 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (124778789521796249832926266227299596396480545732747079057561288113307691999158227633319707405573214576011682331823512394895135895209461144750409859963505601 : Int) * 100000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082P05AtanShifted.hi) = N3.frac (124778789521796249832926266227299596396480545732747079057561288113307691999158227633319707405573214576011682331823512394895135895209461144750409859963505601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) - (40855927945989880313005468242196101070111609726812114468522034565633610646836183578315266450050628086043292379666734451253429807318244230357 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (124778789521868948236924945514481976222094907153241356537966506187007438773358466585389520252988550401888141752654627017486573888581181212410937705793107007 : Int) * 200000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082P05AtanShifted.lo) = N3.frac (124778789521868948236924945514481976222094907153241356537966506187007438773358466585389520252988550401888141752654627017486573888581181212410937705793107007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G008082P05AtanPositive.lo = N3.frac (124778789521796249832926266227299596396480545732747079057561288113307691999158227633319707405573214576011682331823512394895135895209461144750409859963505601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_634f1fb229a9f646
  have hBridge46 : q11EdgeS000G008082P05AtanPositive.hi = N3.frac (124778789521868948236924945514481976222094907153241356537966506187007438773358466585389520252988550401888141752654627017486573888581181212410937705793107007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_38d640797abec558
  have hInt47 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (124778789521796249832926266227299596396480545732747079057561288113307691999158227633319707405573214576011682331823512394895135895209461144750409859963505601 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (124778789521796249832926266227299596396480545732747079057561288113307691999158227633319707405573214576011682331823512394895135895209461144750409859963505601 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082P05AtanShifted.hi) = q11EdgeS000G008082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (124778789521868948236924945514481976222094907153241356537966506187007438773358466585389520252988550401888141752654627017486573888581181212410937705793107007 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (124778789521868948236924945514481976222094907153241356537966506187007438773358466585389520252988550401888141752654627017486573888581181212410937705793107007 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082P05AtanShifted.lo) = q11EdgeS000G008082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G008082P05AtanValue_exact : atanI q11EdgeS000G008082P05AtanArgument = q11EdgeS000G008082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G008082P05AtanArgument q11EdgeS000G008082P05AtanMagnitude q11EdgeS000G008082P05AtanPositive q11EdgeS000G008082P05AtanValue
    q11EdgeS000G008082P05AtanMagnitude_exact q11EdgeS000G008082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P05AtanArgument = N3.frac (3828391062187310412877) (37324200475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37324200475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37324200474999999999 rfl
  have hInt7 : (0 : Int) * 37324200475000000000 ≤ (3828391062187310412877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828391062187310412877 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G008082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082P05AtanPositive.lo = N3.frac (124778789521796249832926266227299596396480545732747079057561288113307691999158227633319707405573214576011682331823512394895135895209461144750409859963505601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_634f1fb229a9f646
  have hBridge10 : q11EdgeS000G008082P05AtanPositive.hi = N3.frac (124778789521868948236924945514481976222094907153241356537966506187007438773358466585389520252988550401888141752654627017486573888581181212410937705793107007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_38d640797abec558
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1716389677688 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) ≤ (124778789521796249832926266227299596396480545732747079057561288113307691999158227633319707405573214576011682331823512394895135895209461144750409859963505601 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 54864926935651349087678768466195011544863316620260705703543069481473564142086899595844310190802509391845989292988334990115566751271636771634255310803173376 rfl
  have hInt13 : (124778789521796249832926266227299596396480545732747079057561288113307691999158227633319707405573214576011682331823512394895135895209461144750409859963505601 : Int) * 1099511627776 < ((1716389677688 : Int)+1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25067813142218798336135418365629119924765040538333635178731652252149230616379920365650503967892509677208082449575776301427563449804894428365744689196826623 rfl
  have hBridge14 : (rdn q11EdgeS000G008082P05AtanPositive.lo) = N3.frac (1716389677688) 1099511627776 := root129_rdn_cert (1716389677688 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1716389677690 : Int)-1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) < (124778789521868948236924945514481976222094907153241356537966506187007438773358466585389520252988550401888141752654627017486573888581181212410937705793107007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 54864927375086332067938396281120424765673598435027633119132058127760620142060447887662904287222690000420959024372115191283466788626933523114070347121426431 rfl
  have hInt17 : (124778789521868948236924945514481976222094907153241356537966506187007438773358466585389520252988550401888141752654627017486573888581181212410937705793107007 : Int) * 1099511627776 ≤ (1716389677690 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25067812702783815355875790550703706703954758723566707763142663605862174616406372073831909871472329068633112718191996100259663412449597676885929652878573568 rfl
  have hBridge18 : (rup q11EdgeS000G008082P05AtanPositive.hi) = N3.frac (1716389677690) 1099511627776 := root129_rup_cert (1716389677690 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G008082P05AtanValue.lo = N3.frac (214548709711) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G008082P05AtanValue.hi = N3.frac (858194838845) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1716389677688 : Int) * 137438953472 = (214548709711 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G008082P05AtanPositive.lo) = q11EdgeS000G008082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1716389677690 : Int) * 549755813888 = (858194838845 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G008082P05AtanPositive.hi) = q11EdgeS000G008082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G008082P05 : EV := ⟨⟨((-940536471971 : Rat) / 1099511627776), ((-29391764749 : Rat) / 34359738368)⟩, ⟨((468566681303 : Rat) / 1099511627776), ((58570835163 : Rat) / 137438953472)⟩, ⟨((214548709711 : Rat) / 137438953472), ((858194838845 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G008082P05AtU_exact : edge q11EdgeS000G008082P05U q11EdgeS000G008082Y = q11EdgeS000G008082P05 := by
  refine q11Edge082_exact q11EdgeS000G008082P05U q11EdgeS000G008082Y q11EdgeS000G008082P05LogArgument q11EdgeS000G008082P05AtanArgument q11EdgeS000G008082P05LogValue q11EdgeS000G008082P05AtanValue q11EdgeS000G008082P05
    q11EdgeS000G008082P05LogArgument_exact q11EdgeS000G008082P05AtanArgument_exact q11EdgeS000G008082P05LogValue_exact q11EdgeS000G008082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P05U = N3.frac (3828391062187310412877) (2500106260059197802500) := rfl
  have hBridge5 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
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
  have hInt17 : 0 < (2500106260059197802500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500106260059197802499 rfl
  have hInt18 : (0 : Int) * 2500106260059197802500 ≤ (3828391062187310412877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828391062187310412877 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G008082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000042504023679121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000042504023679120 rfl
  have hInt22 : (0 : Int) * 1000042504023679121 ≤ (14929680190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14929680190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G008082P05LogValue.lo = N3.frac (468566681303) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G008082P05LogValue.hi = N3.frac (58570835163) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (468566681303 : Int) * (1099511627776 : Int) = (468566681303 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P05LogValue.lo) = N3.frac (468566681303) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (58570835163 : Int) * (137438953472 : Int) = (58570835163 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P05LogValue.hi) = N3.frac (58570835163) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G008082P05AtanValue.lo = N3.frac (214548709711) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G008082P05AtanValue.hi = N3.frac (858194838845) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((468566681303 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-630944946473 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P05LogValue.lo) - (1 : Rat)) = N3.frac (-630944946473) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500106260059197802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748895903610656149947537162240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3828391062187310412877 : Int) * (-630944946473 : Int) * (2748895903610656149947537162240000 : Int) = (-2415503993809484182752514294932821 : Int) * 2500106260059197802500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P05LogValue.lo) - (1 : Rat))) = N3.frac (-2415503993809484182752514294932821) (2748895903610656149947537162240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073787462347912558573256704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14929680190000000 : Int) * (214548709711 : Int) * (1073787462347912558573256704 : Int) = (25024559540331072852265625 : Int) * 1000042504023679121 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G008082Y * q11EdgeS000G008082P05AtanValue.lo) = N3.frac (25024559540331072852265625) (1073787462347912558573256704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748895903610656149947537162240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073787462347912558573256704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748895903610656149947537162240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2415503993809484182752514294932821 : Int) * 1073787462347912558573256704 + (25024559540331072852265625 : Int) * 2748895903610656149947537162240000) * (2748895903610656149947537162240000 : Int) = (-2351441121386236636250714294932821 : Int) * 2748895903610656149947537162240000 * 1073787462347912558573256704 := rfl
  have hBridge57 : ((q11EdgeS000G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P05AtanValue.lo)) = N3.frac (-2351441121386236636250714294932821) (2748895903610656149947537162240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((58570835163 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-78868118309 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P05LogValue.hi) - (1 : Rat)) = N3.frac (-78868118309) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500106260059197802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (20212469879490118749614243840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3828391062187310412877 : Int) * (-78868118309 : Int) * (20212469879490118749614243840000 : Int) = (-17761058777982763174193580768529 : Int) * 2500106260059197802500 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS000G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P05LogValue.hi) - (1 : Rat))) = N3.frac (-17761058777982763174193580768529) (20212469879490118749614243840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295149849391650234293026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14929680190000000 : Int) * (858194838845 : Int) * (4295149849391650234293026816 : Int) = (100098238161440929535546875 : Int) * 1000042504023679121 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G008082Y * q11EdgeS000G008082P05AtanValue.hi) = N3.frac (100098238161440929535546875) (4295149849391650234293026816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (20212469879490118749614243840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295149849391650234293026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343611987951332018743442145280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-17761058777982763174193580768529 : Int) * 4295149849391650234293026816 + (100098238161440929535546875 : Int) * 20212469879490118749614243840000) * (343611987951332018743442145280000 : Int) = (-293930140172791699598447123064993 : Int) * 20212469879490118749614243840000 * 4295149849391650234293026816 := rfl
  have hBridge77 : ((q11EdgeS000G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P05AtanValue.hi)) = N3.frac (-293930140172791699598447123064993) (343611987951332018743442145280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748895903610656149947537162240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-940536471971 : Int) * 2748895903610656149947537162240000 ≤ (-2351441121386236636250714294932821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2696766145300875249324473297403904 rfl
  have hInt80 : (-2351441121386236636250714294932821 : Int) * 1099511627776 < ((-940536471971 : Int)+1) * 2748895903610656149947537162240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52129758309780900623063864836095 rfl
  have hBridge81 : (rdn ((q11EdgeS000G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P05AtanValue.lo))) = N3.frac (-940536471971) 1099511627776 := root129_rdn_cert (-940536471971 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343611987951332018743442145280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-940536471968 : Int)-1) * 343611987951332018743442145280000 < (-293930140172791699598447123064993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186301451433454033661297984274431 rfl
  have hInt84 : (-293930140172791699598447123064993 : Int) * 1099511627776 ≤ (-940536471968 : Int) * 343611987951332018743442145280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157310536517877985082144161005568 rfl
  have hBridge85 : (rup ((q11EdgeS000G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P05AtanValue.hi))) = N3.frac (-940536471968) 1099511627776 := root129_rup_cert (-940536471968 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G008082P05.g.lo = N3.frac (-940536471971) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-940536471971 : Int) * 1099511627776 = (-940536471971 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P05AtanValue.lo))) = q11EdgeS000G008082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G008082P05.g.hi = N3.frac (-29391764749) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-940536471968 : Int) * 34359738368 = (-29391764749 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P05AtanValue.hi))) = q11EdgeS000G008082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G008082P05.l.lo = N3.frac (468566681303) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (468566681303 : Int) * 1099511627776 = (468566681303 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P05LogValue.lo) = q11EdgeS000G008082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G008082P05.l.hi = N3.frac (58570835163) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (58570835163 : Int) * 137438953472 = (58570835163 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P05LogValue.hi) = q11EdgeS000G008082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G008082P05.a.lo = N3.frac (214548709711) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214548709711 : Int) * 137438953472 = (214548709711 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G008082P05AtanValue.lo = q11EdgeS000G008082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G008082P05.a.hi = N3.frac (858194838845) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (858194838845 : Int) * 549755813888 = (858194838845 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G008082P05AtanValue.hi = q11EdgeS000G008082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G008082P05_exact : edge (q11EdgeS000G008082X - pinnedEdge 5) q11EdgeS000G008082Y = q11EdgeS000G008082P05 := by
  rw [q11EdgeS000G008082P05U_exact]
  exact q11EdgeS000G008082P05AtU_exact

end Li2Lean.P0.Q11Data
end
