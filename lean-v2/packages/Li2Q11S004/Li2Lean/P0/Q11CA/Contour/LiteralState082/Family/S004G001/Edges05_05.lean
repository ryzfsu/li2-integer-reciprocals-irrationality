/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G001.Coordinates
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
def q11EdgeS004G001082P05U : Rat := ((3654852868275381366677 : Rat) / 2669378786309616302500)
def q11EdgeS004G001082P05LogArgument : Rat := ((15578547721956429309512846056384892326022329 : Rat) / 7125583104799800175482379784773771506250000)
def q11EdgeS004G001082P05AtanArgument : Rat := ((3654852868275381366677 : Rat) / 1490167182975000000000)
theorem q11EdgeS004G001082P05U_exact : q11EdgeS004G001082X - pinnedEdge 5 = q11EdgeS004G001082P05U := by
  have hBridge1 : q11EdgeS004G001082X = N3.frac (11981118612592591262729) (5338757572619232605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2669378786309616302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11981118612592591262729 : Int) * 32 - (28 : Int) * 5338757572619232605000) * (2669378786309616302500 : Int) = (3654852868275381366677 : Int) * 5338757572619232605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G001082X - pinnedEdge 5) = N3.frac (3654852868275381366677) (2669378786309616302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G001082P05U = N3.frac (3654852868275381366677) (2669378786309616302500) := rfl
  have hInt9 : (2669378786309616302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2669378786309616302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3654852868275381366677 : Int) * 2669378786309616302500 = (3654852868275381366677 : Int) * 2669378786309616302500 := rfl
  have hBridge12 : (q11EdgeS004G001082X - pinnedEdge 5) = q11EdgeS004G001082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G001082P05LogArgument_exact : q11EdgeS004G001082P05U ^ 2 + q11EdgeS004G001082Y ^ 2 = q11EdgeS004G001082P05LogArgument := by
  have hBridge1 : q11EdgeS004G001082P05U = N3.frac (3654852868275381366677) (2669378786309616302500) := rfl
  have hInt2 : (2669378786309616302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2669378786309616302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7125583104799800175482379784773771506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3654852868275381366677 : Int) * (3654852868275381366677 : Int) * (7125583104799800175482379784773771506250000 : Int) = (13357949488740782179662221056384892326022329 : Int) * 2669378786309616302500 * 2669378786309616302500 := rfl
  have hBridge6 : (q11EdgeS004G001082P05U * q11EdgeS004G001082P05U) = N3.frac (13357949488740782179662221056384892326022329) (7125583104799800175482379784773771506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P05U ^ 2) = (q11EdgeS004G001082P05U * q11EdgeS004G001082P05U) := pow_two q11EdgeS004G001082P05U
  have hBridge8 : (q11EdgeS004G001082P05U ^ 2) = N3.frac (13357949488740782179662221056384892326022329) (7125583104799800175482379784773771506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt10 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1140093296767968028077180765563803441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (596066873190000000 : Int) * (596066873190000000 : Int) * (1140093296767968028077180765563803441 : Int) = (355295717314503540776100000000000000 : Int) * 1067751514523846521 * 1067751514523846521 := rfl
  have hBridge14 : (q11EdgeS004G001082Y * q11EdgeS004G001082Y) = N3.frac (355295717314503540776100000000000000) (1140093296767968028077180765563803441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G001082Y ^ 2) = (q11EdgeS004G001082Y * q11EdgeS004G001082Y) := pow_two q11EdgeS004G001082Y
  have hBridge16 : (q11EdgeS004G001082Y ^ 2) = N3.frac (355295717314503540776100000000000000) (1140093296767968028077180765563803441) := hBridge15.trans hBridge14
  have hInt17 : (7125583104799800175482379784773771506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1140093296767968028077180765563803441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7125583104799800175482379784773771506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((13357949488740782179662221056384892326022329 : Int) * 1140093296767968028077180765563803441 + (355295717314503540776100000000000000 : Int) * 7125583104799800175482379784773771506250000) * (7125583104799800175482379784773771506250000 : Int) = (15578547721956429309512846056384892326022329 : Int) * 7125583104799800175482379784773771506250000 * 1140093296767968028077180765563803441 := rfl
  have hBridge21 : ((q11EdgeS004G001082P05U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = N3.frac (15578547721956429309512846056384892326022329) (7125583104799800175482379784773771506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G001082P05LogArgument = N3.frac (15578547721956429309512846056384892326022329) (7125583104799800175482379784773771506250000) := rfl
  have hInt23 : (7125583104799800175482379784773771506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7125583104799800175482379784773771506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15578547721956429309512846056384892326022329 : Int) * 7125583104799800175482379784773771506250000 = (15578547721956429309512846056384892326022329 : Int) * 7125583104799800175482379784773771506250000 := rfl
  have hBridge26 : ((q11EdgeS004G001082P05U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = q11EdgeS004G001082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G001082P05AtanArgument_exact : q11EdgeS004G001082P05U / q11EdgeS004G001082Y = q11EdgeS004G001082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G001082P05U = N3.frac (3654852868275381366677) (2669378786309616302500) := rfl
  have hBridge2 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt3 : (2669378786309616302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1490167182975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (596066873190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3654852868275381366677 : Int) * 1067751514523846521 * (1490167182975000000000 : Int) = (3654852868275381366677 : Int) * 2669378786309616302500 * (596066873190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G001082P05U / q11EdgeS004G001082Y) = N3.frac (3654852868275381366677) (1490167182975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G001082P05AtanArgument = N3.frac (3654852868275381366677) (1490167182975000000000) := rfl
  have hInt10 : (1490167182975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1490167182975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3654852868275381366677 : Int) * 1490167182975000000000 = (3654852868275381366677 : Int) * 1490167182975000000000 := rfl
  have hBridge13 : (q11EdgeS004G001082P05U / q11EdgeS004G001082Y) = q11EdgeS004G001082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G001082P05LogK : Int := 1
def q11EdgeS004G001082P05LogDown : Rat := ((600961146345 : Rat) / 549755813888)
def q11EdgeS004G001082P05LogUp : Rat := ((1201922292691 : Rat) / 1099511627776)
def q11EdgeS004G001082P05LogY : Rat := ((51205332457 : Rat) / 1150716960233)
theorem q11EdgeS004G001082P05LogK_exact : logRed q11EdgeS004G001082P05LogArgument = q11EdgeS004G001082P05LogK := by
  have hBridge1 : q11EdgeS004G001082P05LogArgument = N3.frac (15578547721956429309512846056384892326022329) (7125583104799800175482379784773771506250000) := rfl
  have hInt2 : (7125583104799800175482379784773771506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (478161665735716670923092668904282894751769 : Int) * 15578547721956429309512846056384892326022329 + (-1045397158227842869504250776206694848676177 : Int) * 7125583104799800175482379784773771506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G001082P05LogArgument.num = (15578547721956429309512846056384892326022329 : Int) ∧ q11EdgeS004G001082P05LogArgument.den = (7125583104799800175482379784773771506250000 : Nat) := N3.canonical hInt2 (478161665735716670923092668904282894751769) (-1045397158227842869504250776206694848676177) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 15578547721956429309512846056384892326022329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (15578547721956429309512846056384892326022329 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 15578547721956429309512846056384892326022329 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 7125583104799800175482379784773771506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7125583104799800175482379784773771506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7125583104799800175482379784773771506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (7125583104799800175482379784773771506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14251166209599600350964759569547543012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15578547721956429309512846056384892326022329 : Int) * 1 * (14251166209599600350964759569547543012500000 : Int) = (15578547721956429309512846056384892326022329 : Int) * 7125583104799800175482379784773771506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G001082P05LogArgument / pow2z (1 : Int)) = N3.frac (15578547721956429309512846056384892326022329) (14251166209599600350964759569547543012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (14251166209599600350964759569547543012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14251166209599600350964759569547543012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (15578547721956429309512846056384892326022329 : Int) * 3 ≤ (4 : Int) * 14251166209599600350964759569547543012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10269021672529113475320500109035495071933013 rfl
  have hBridge42 : (q11EdgeS004G001082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (14251166209599600350964759569547543012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14251166209599600350964759569547543012499999 rfl
  have hInt45 : (2 : Int) * 14251166209599600350964759569547543012500000 ≤ (15578547721956429309512846056384892326022329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18233310746670087226609019030059590953066987 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G001082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G001082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G001082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 15578547721956429309512846056384892326022329 : Int) - (Nat.log2 7125583104799800175482379784773771506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G001082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G001082P05LogDown_exact : rdn (q11EdgeS004G001082P05LogArgument / pow2z q11EdgeS004G001082P05LogK) = q11EdgeS004G001082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G001082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G001082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P05LogArgument = N3.frac (15578547721956429309512846056384892326022329) (7125583104799800175482379784773771506250000) := rfl
  have hInt10 : (7125583104799800175482379784773771506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14251166209599600350964759569547543012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15578547721956429309512846056384892326022329 : Int) * 1 * (14251166209599600350964759569547543012500000 : Int) = (15578547721956429309512846056384892326022329 : Int) * 7125583104799800175482379784773771506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P05LogArgument / pow2z q11EdgeS004G001082P05LogK) = N3.frac (15578547721956429309512846056384892326022329) (14251166209599600350964759569547543012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14251166209599600350964759569547543012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1201922292690 : Int) * 14251166209599600350964759569547543012500000 ≤ (15578547721956429309512846056384892326022329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6201504711852613813054835818912513487610304 rfl
  have hInt18 : (15578547721956429309512846056384892326022329 : Int) * 1099511627776 < ((1201922292690 : Int)+1) * 14251166209599600350964759569547543012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8049661497746986537909923750635029524889695 rfl
  have hBridge19 : (rdn (q11EdgeS004G001082P05LogArgument / pow2z q11EdgeS004G001082P05LogK)) = N3.frac (1201922292690) 1099511627776 := root129_rdn_cert (1201922292690 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082P05LogDown = N3.frac (600961146345) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1201922292690 : Int) * 549755813888 = (600961146345 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G001082P05LogArgument / pow2z q11EdgeS004G001082P05LogK)) = q11EdgeS004G001082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082P05LogUp_exact : rup (q11EdgeS004G001082P05LogArgument / pow2z q11EdgeS004G001082P05LogK) = q11EdgeS004G001082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G001082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G001082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P05LogArgument = N3.frac (15578547721956429309512846056384892326022329) (7125583104799800175482379784773771506250000) := rfl
  have hInt10 : (7125583104799800175482379784773771506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14251166209599600350964759569547543012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15578547721956429309512846056384892326022329 : Int) * 1 * (14251166209599600350964759569547543012500000 : Int) = (15578547721956429309512846056384892326022329 : Int) * 7125583104799800175482379784773771506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P05LogArgument / pow2z q11EdgeS004G001082P05LogK) = N3.frac (15578547721956429309512846056384892326022329) (14251166209599600350964759569547543012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14251166209599600350964759569547543012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1201922292691 : Int)-1) * 14251166209599600350964759569547543012500000 < (15578547721956429309512846056384892326022329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6201504711852613813054835818912513487610303 rfl
  have hInt18 : (15578547721956429309512846056384892326022329 : Int) * 1099511627776 ≤ (1201922292691 : Int) * 14251166209599600350964759569547543012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8049661497746986537909923750635029524889696 rfl
  have hBridge19 : (rup (q11EdgeS004G001082P05LogArgument / pow2z q11EdgeS004G001082P05LogK)) = N3.frac (1201922292691) 1099511627776 := root129_rup_cert (1201922292691 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082P05LogUp = N3.frac (1201922292691) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1201922292691 : Int) * 1099511627776 = (1201922292691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G001082P05LogArgument / pow2z q11EdgeS004G001082P05LogK)) = q11EdgeS004G001082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082P05LogY_exact : logCoordinate q11EdgeS004G001082P05LogDown = q11EdgeS004G001082P05LogY := by
  have hBridge1 : q11EdgeS004G001082P05LogDown = N3.frac (600961146345) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((600961146345 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (51205332457 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G001082P05LogDown - (1 : Rat)) = N3.frac (51205332457) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((600961146345 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1150716960233 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G001082P05LogDown + (1 : Rat)) = N3.frac (1150716960233) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51205332457 : Int) * 549755813888 * (1150716960233 : Int) = (51205332457 : Int) * 549755813888 * (1150716960233 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G001082P05LogDown - (1 : Rat)) / (q11EdgeS004G001082P05LogDown + (1 : Rat))) = N3.frac (51205332457) (1150716960233) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G001082P05LogDown = ((q11EdgeS004G001082P05LogDown - (1 : Rat)) / (q11EdgeS004G001082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G001082P05LogDown = N3.frac (51205332457) (1150716960233) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G001082P05LogY = N3.frac (51205332457) (1150716960233) := rfl
  have hInt23 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51205332457 : Int) * 1150716960233 = (51205332457 : Int) * 1150716960233 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G001082P05LogDown = q11EdgeS004G001082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G001082P05LogH0 : Rat := ((14114817899817325970898020234280690318110730845113971234972685733899366801072726657673349587572898671688089787721246434724652 : Rat) / 14105496591422827823878476166499679476430521158161909384425543552361034368422226442873603946449691018220108109580177384605785)
def q11EdgeS004G001082P05LogH1 : Rat := ((3555056410835407767212732310285628653710293612913424259722167088670279981802728986113906294463659683 : Rat) / 10652495319462521054492572483912130418535763021421651903922641896039532685393603544189408804084293065)
def q11EdgeS004G001082P05LogH2 : Rat := ((1611235744650701461464172333584737884718044215109244912544228707545902827872 : Rat) / 8044782811841761444522690733192290056109497920027992633715696055433030806585)
def q11EdgeS004G001082P05LogH3 : Rat := ((173851593390267655646884288651509925745139843813839 : Rat) / 1215086766974896084582262733053416739724494777236053)
def q11EdgeS004G001082P05LogH4 : Rat := ((14589242622894919816468820 : Rat) / 131090802734219694638014611)
def q11EdgeS004G001082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082P05LogP1 : Rat := ((2621986072031897656849 : Rat) / 1324149522567875703414289)
def q11EdgeS004G001082P05LogP2 : Rat := ((6874810961929259607976044274768456556608801 : Rat) / 1753371958116733166785371909167989523411969375521)
def q11EdgeS004G001082P05LogP3 : Rat := ((18025658590030731302350731324086090240054351070791743677431328049 : Rat) / 2321726641224173577062825608424903335096536196256274930365280246878219569)
def q11EdgeS004G001082P05LogP4 : Rat := ((47263025762262711798920067830214753233177538545625539660384493627506003375869350657601 : Rat) / 3074313223510107086433642852499893338682759890742179481651556102753111886116480099333162714021441)
def q11EdgeS004G001082P05LogP5 : Rat := ((123922995270737593319128585126868479558736468562482411923434586450230881525045232039284779047604609191559249 : Rat) / 4070850387135015244986573208225015721913570319815846864192076061287455806182460733874055973001353829212152412577251770449)
def q11EdgeS004G001082P05LogP6 : Rat := ((324924367604348692028401638982533184934907462380213692622440356366716875043038407252721514115209396632720807700203036231854146401 : Rat) / 5390414596570082413200311284287406853626327677427595542266346435511035412204986075915115838857138502409582854419665583899623377183937559374545761)
theorem q11EdgeS004G001082P05LogH6_exact : hsum (q11EdgeS004G001082P05LogY ^ 2) 6 0 = q11EdgeS004G001082P05LogH6 := by
  have hBridge1 : q11EdgeS004G001082P05LogY = N3.frac (51205332457) (1150716960233) := rfl
  have hInt2 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51205332457 : Int) * (51205332457 : Int) * (1324149522567875703414289 : Int) = (2621986072031897656849 : Int) * 1150716960233 * 1150716960233 := rfl
  have hBridge6 : (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) = N3.frac (2621986072031897656849) (1324149522567875703414289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P05LogY ^ 2) = (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) := pow_two q11EdgeS004G001082P05LogY
  have hBridge8 : (q11EdgeS004G001082P05LogY ^ 2) = N3.frac (2621986072031897656849) (1324149522567875703414289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G001082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G001082P05LogH5_exact : hsum (q11EdgeS004G001082P05LogY ^ 2) 5 1 = q11EdgeS004G001082P05LogH5 := by
  have hBridge1 : q11EdgeS004G001082P05LogY = N3.frac (51205332457) (1150716960233) := rfl
  have hInt2 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51205332457 : Int) * (51205332457 : Int) * (1324149522567875703414289 : Int) = (2621986072031897656849 : Int) * 1150716960233 * 1150716960233 := rfl
  have hBridge6 : (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) = N3.frac (2621986072031897656849) (1324149522567875703414289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P05LogY ^ 2) = (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) := pow_two q11EdgeS004G001082P05LogY
  have hBridge8 : (q11EdgeS004G001082P05LogY ^ 2) = N3.frac (2621986072031897656849) (1324149522567875703414289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2621986072031897656849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1324149522567875703414289 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G001082P05LogY ^ 2) * q11EdgeS004G001082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082P05LogY ^ 2) * q11EdgeS004G001082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082P05LogY ^ 2) * q11EdgeS004G001082P05LogH6)) = q11EdgeS004G001082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P05LogY ^ 2) 5 0 q11EdgeS004G001082P05LogH6 q11EdgeS004G001082P05LogH5 q11EdgeS004G001082P05LogH6_exact hBridge32
theorem q11EdgeS004G001082P05LogH4_exact : hsum (q11EdgeS004G001082P05LogY ^ 2) 4 2 = q11EdgeS004G001082P05LogH4 := by
  have hBridge1 : q11EdgeS004G001082P05LogY = N3.frac (51205332457) (1150716960233) := rfl
  have hInt2 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51205332457 : Int) * (51205332457 : Int) * (1324149522567875703414289 : Int) = (2621986072031897656849 : Int) * 1150716960233 * 1150716960233 := rfl
  have hBridge6 : (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) = N3.frac (2621986072031897656849) (1324149522567875703414289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P05LogY ^ 2) = (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) := pow_two q11EdgeS004G001082P05LogY
  have hBridge8 : (q11EdgeS004G001082P05LogY ^ 2) = N3.frac (2621986072031897656849) (1324149522567875703414289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P05LogH4 = N3.frac (14589242622894919816468820) (131090802734219694638014611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14565644748246632737557179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2621986072031897656849 : Int) * (1 : Int) * (14565644748246632737557179 : Int) = (2621986072031897656849 : Int) * 1324149522567875703414289 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G001082P05LogY ^ 2) * q11EdgeS004G001082P05LogH5) = N3.frac (2621986072031897656849) (14565644748246632737557179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14565644748246632737557179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (131090802734219694638014611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14565644748246632737557179 + (2621986072031897656849 : Int) * 9) * (131090802734219694638014611 : Int) = (14589242622894919816468820 : Int) * 9 * 14565644748246632737557179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082P05LogY ^ 2) * q11EdgeS004G001082P05LogH5)) = N3.frac (14589242622894919816468820) (131090802734219694638014611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (131090802734219694638014611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (131090802734219694638014611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14589242622894919816468820 : Int) * 131090802734219694638014611 = (14589242622894919816468820 : Int) * 131090802734219694638014611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082P05LogY ^ 2) * q11EdgeS004G001082P05LogH5)) = q11EdgeS004G001082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P05LogY ^ 2) 4 1 q11EdgeS004G001082P05LogH5 q11EdgeS004G001082P05LogH4 q11EdgeS004G001082P05LogH5_exact hBridge32
theorem q11EdgeS004G001082P05LogH3_exact : hsum (q11EdgeS004G001082P05LogY ^ 2) 3 3 = q11EdgeS004G001082P05LogH3 := by
  have hBridge1 : q11EdgeS004G001082P05LogY = N3.frac (51205332457) (1150716960233) := rfl
  have hInt2 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51205332457 : Int) * (51205332457 : Int) * (1324149522567875703414289 : Int) = (2621986072031897656849 : Int) * 1150716960233 * 1150716960233 := rfl
  have hBridge6 : (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) = N3.frac (2621986072031897656849) (1324149522567875703414289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P05LogY ^ 2) = (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) := pow_two q11EdgeS004G001082P05LogY
  have hBridge8 : (q11EdgeS004G001082P05LogY ^ 2) = N3.frac (2621986072031897656849) (1324149522567875703414289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P05LogH3 = N3.frac (173851593390267655646884288651509925745139843813839) (1215086766974896084582262733053416739724494777236053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P05LogH4 = N3.frac (14589242622894919816468820) (131090802734219694638014611) := rfl
  have hInt19 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (131090802734219694638014611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (173583823853556583511751819007630962817784968176579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2621986072031897656849 : Int) * (14589242622894919816468820 : Int) * (173583823853556583511751819007630962817784968176579 : Int) = (38252790958724590733209949125566132479267948180 : Int) * 1324149522567875703414289 * 131090802734219694638014611 := rfl
  have hBridge23 : ((q11EdgeS004G001082P05LogY ^ 2) * q11EdgeS004G001082P05LogH4) = N3.frac (38252790958724590733209949125566132479267948180) (173583823853556583511751819007630962817784968176579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (173583823853556583511751819007630962817784968176579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1215086766974896084582262733053416739724494777236053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 173583823853556583511751819007630962817784968176579 + (38252790958724590733209949125566132479267948180 : Int) * 7) * (1215086766974896084582262733053416739724494777236053 : Int) = (173851593390267655646884288651509925745139843813839 : Int) * 7 * 173583823853556583511751819007630962817784968176579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082P05LogY ^ 2) * q11EdgeS004G001082P05LogH4)) = N3.frac (173851593390267655646884288651509925745139843813839) (1215086766974896084582262733053416739724494777236053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1215086766974896084582262733053416739724494777236053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1215086766974896084582262733053416739724494777236053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173851593390267655646884288651509925745139843813839 : Int) * 1215086766974896084582262733053416739724494777236053 = (173851593390267655646884288651509925745139843813839 : Int) * 1215086766974896084582262733053416739724494777236053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082P05LogY ^ 2) * q11EdgeS004G001082P05LogH4)) = q11EdgeS004G001082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P05LogY ^ 2) 3 2 q11EdgeS004G001082P05LogH4 q11EdgeS004G001082P05LogH3 q11EdgeS004G001082P05LogH4_exact hBridge32
theorem q11EdgeS004G001082P05LogH2_exact : hsum (q11EdgeS004G001082P05LogY ^ 2) 2 4 = q11EdgeS004G001082P05LogH2 := by
  have hBridge1 : q11EdgeS004G001082P05LogY = N3.frac (51205332457) (1150716960233) := rfl
  have hInt2 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51205332457 : Int) * (51205332457 : Int) * (1324149522567875703414289 : Int) = (2621986072031897656849 : Int) * 1150716960233 * 1150716960233 := rfl
  have hBridge6 : (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) = N3.frac (2621986072031897656849) (1324149522567875703414289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P05LogY ^ 2) = (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) := pow_two q11EdgeS004G001082P05LogY
  have hBridge8 : (q11EdgeS004G001082P05LogY ^ 2) = N3.frac (2621986072031897656849) (1324149522567875703414289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P05LogH2 = N3.frac (1611235744650701461464172333584737884718044215109244912544228707545902827872) (8044782811841761444522690733192290056109497920027992633715696055433030806585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P05LogH3 = N3.frac (173851593390267655646884288651509925745139843813839) (1215086766974896084582262733053416739724494777236053) := rfl
  have hInt19 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1215086766974896084582262733053416739724494777236053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1608956562368352288904538146638458011221899584005598526743139211086606161317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2621986072031897656849 : Int) * (173851593390267655646884288651509925745139843813839 : Int) * (1608956562368352288904538146638458011221899584005598526743139211086606161317 : Int) = (455836456469834511926837389255974699228926220729277160217899291859333311 : Int) * 1324149522567875703414289 * 1215086766974896084582262733053416739724494777236053 := rfl
  have hBridge23 : ((q11EdgeS004G001082P05LogY ^ 2) * q11EdgeS004G001082P05LogH3) = N3.frac (455836456469834511926837389255974699228926220729277160217899291859333311) (1608956562368352288904538146638458011221899584005598526743139211086606161317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1608956562368352288904538146638458011221899584005598526743139211086606161317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8044782811841761444522690733192290056109497920027992633715696055433030806585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1608956562368352288904538146638458011221899584005598526743139211086606161317 + (455836456469834511926837389255974699228926220729277160217899291859333311 : Int) * 5) * (8044782811841761444522690733192290056109497920027992633715696055433030806585 : Int) = (1611235744650701461464172333584737884718044215109244912544228707545902827872 : Int) * 5 * 1608956562368352288904538146638458011221899584005598526743139211086606161317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082P05LogY ^ 2) * q11EdgeS004G001082P05LogH3)) = N3.frac (1611235744650701461464172333584737884718044215109244912544228707545902827872) (8044782811841761444522690733192290056109497920027992633715696055433030806585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8044782811841761444522690733192290056109497920027992633715696055433030806585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8044782811841761444522690733192290056109497920027992633715696055433030806585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1611235744650701461464172333584737884718044215109244912544228707545902827872 : Int) * 8044782811841761444522690733192290056109497920027992633715696055433030806585 = (1611235744650701461464172333584737884718044215109244912544228707545902827872 : Int) * 8044782811841761444522690733192290056109497920027992633715696055433030806585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082P05LogY ^ 2) * q11EdgeS004G001082P05LogH3)) = q11EdgeS004G001082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P05LogY ^ 2) 2 3 q11EdgeS004G001082P05LogH3 q11EdgeS004G001082P05LogH2 q11EdgeS004G001082P05LogH3_exact hBridge32
theorem q11EdgeS004G001082P05LogH1_exact : hsum (q11EdgeS004G001082P05LogY ^ 2) 1 5 = q11EdgeS004G001082P05LogH1 := by
  have hBridge1 : q11EdgeS004G001082P05LogY = N3.frac (51205332457) (1150716960233) := rfl
  have hInt2 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51205332457 : Int) * (51205332457 : Int) * (1324149522567875703414289 : Int) = (2621986072031897656849 : Int) * 1150716960233 * 1150716960233 := rfl
  have hBridge6 : (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) = N3.frac (2621986072031897656849) (1324149522567875703414289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P05LogY ^ 2) = (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) := pow_two q11EdgeS004G001082P05LogY
  have hBridge8 : (q11EdgeS004G001082P05LogY ^ 2) = N3.frac (2621986072031897656849) (1324149522567875703414289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P05LogH1 = N3.frac (3555056410835407767212732310285628653710293612913424259722167088670279981802728986113906294463659683) (10652495319462521054492572483912130418535763021421651903922641896039532685393603544189408804084293065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P05LogH2 = N3.frac (1611235744650701461464172333584737884718044215109244912544228707545902827872) (8044782811841761444522690733192290056109497920027992633715696055433030806585) := rfl
  have hInt19 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8044782811841761444522690733192290056109497920027992633715696055433030806585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10652495319462521054492572483912130418535763021421651903922641896039532685393603544189408804084293065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2621986072031897656849 : Int) * (1611235744650701461464172333584737884718044215109244912544228707545902827872 : Int) * (10652495319462521054492572483912130418535763021421651903922641896039532685393603544189408804084293065 : Int) = (4224637681234082381874815648251847531705939106206958414619789990435753338194471384103359768895328 : Int) * 1324149522567875703414289 * 8044782811841761444522690733192290056109497920027992633715696055433030806585 := rfl
  have hBridge23 : ((q11EdgeS004G001082P05LogY ^ 2) * q11EdgeS004G001082P05LogH2) = N3.frac (4224637681234082381874815648251847531705939106206958414619789990435753338194471384103359768895328) (10652495319462521054492572483912130418535763021421651903922641896039532685393603544189408804084293065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10652495319462521054492572483912130418535763021421651903922641896039532685393603544189408804084293065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10652495319462521054492572483912130418535763021421651903922641896039532685393603544189408804084293065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10652495319462521054492572483912130418535763021421651903922641896039532685393603544189408804084293065 + (4224637681234082381874815648251847531705939106206958414619789990435753338194471384103359768895328 : Int) * 3) * (10652495319462521054492572483912130418535763021421651903922641896039532685393603544189408804084293065 : Int) = (3555056410835407767212732310285628653710293612913424259722167088670279981802728986113906294463659683 : Int) * 3 * 10652495319462521054492572483912130418535763021421651903922641896039532685393603544189408804084293065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082P05LogY ^ 2) * q11EdgeS004G001082P05LogH2)) = N3.frac (3555056410835407767212732310285628653710293612913424259722167088670279981802728986113906294463659683) (10652495319462521054492572483912130418535763021421651903922641896039532685393603544189408804084293065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10652495319462521054492572483912130418535763021421651903922641896039532685393603544189408804084293065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10652495319462521054492572483912130418535763021421651903922641896039532685393603544189408804084293065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3555056410835407767212732310285628653710293612913424259722167088670279981802728986113906294463659683 : Int) * 10652495319462521054492572483912130418535763021421651903922641896039532685393603544189408804084293065 = (3555056410835407767212732310285628653710293612913424259722167088670279981802728986113906294463659683 : Int) * 10652495319462521054492572483912130418535763021421651903922641896039532685393603544189408804084293065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082P05LogY ^ 2) * q11EdgeS004G001082P05LogH2)) = q11EdgeS004G001082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P05LogY ^ 2) 1 4 q11EdgeS004G001082P05LogH2 q11EdgeS004G001082P05LogH1 q11EdgeS004G001082P05LogH2_exact hBridge32
theorem q11EdgeS004G001082P05LogH0_exact : hsum (q11EdgeS004G001082P05LogY ^ 2) 0 6 = q11EdgeS004G001082P05LogH0 := by
  have hBridge1 : q11EdgeS004G001082P05LogY = N3.frac (51205332457) (1150716960233) := rfl
  have hInt2 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51205332457 : Int) * (51205332457 : Int) * (1324149522567875703414289 : Int) = (2621986072031897656849 : Int) * 1150716960233 * 1150716960233 := rfl
  have hBridge6 : (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) = N3.frac (2621986072031897656849) (1324149522567875703414289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P05LogY ^ 2) = (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) := pow_two q11EdgeS004G001082P05LogY
  have hBridge8 : (q11EdgeS004G001082P05LogY ^ 2) = N3.frac (2621986072031897656849) (1324149522567875703414289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P05LogH0 = N3.frac (14114817899817325970898020234280690318110730845113971234972685733899366801072726657673349587572898671688089787721246434724652) (14105496591422827823878476166499679476430521158161909384425543552361034368422226442873603946449691018220108109580177384605785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P05LogH1 = N3.frac (3555056410835407767212732310285628653710293612913424259722167088670279981802728986113906294463659683) (10652495319462521054492572483912130418535763021421651903922641896039532685393603544189408804084293065) := rfl
  have hInt19 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10652495319462521054492572483912130418535763021421651903922641896039532685393603544189408804084293065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14105496591422827823878476166499679476430521158161909384425543552361034368422226442873603946449691018220108109580177384605785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2621986072031897656849 : Int) * (3555056410835407767212732310285628653710293612913424259722167088670279981802728986113906294463659683 : Int) * (14105496591422827823878476166499679476430521158161909384425543552361034368422226442873603946449691018220108109580177384605785 : Int) = (9321308394498147019544067781010841680209686952061850547142181538332432650500214799745641123207653467981678141069050118867 : Int) * 1324149522567875703414289 * 10652495319462521054492572483912130418535763021421651903922641896039532685393603544189408804084293065 := rfl
  have hBridge23 : ((q11EdgeS004G001082P05LogY ^ 2) * q11EdgeS004G001082P05LogH1) = N3.frac (9321308394498147019544067781010841680209686952061850547142181538332432650500214799745641123207653467981678141069050118867) (14105496591422827823878476166499679476430521158161909384425543552361034368422226442873603946449691018220108109580177384605785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14105496591422827823878476166499679476430521158161909384425543552361034368422226442873603946449691018220108109580177384605785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14105496591422827823878476166499679476430521158161909384425543552361034368422226442873603946449691018220108109580177384605785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14105496591422827823878476166499679476430521158161909384425543552361034368422226442873603946449691018220108109580177384605785 + (9321308394498147019544067781010841680209686952061850547142181538332432650500214799745641123207653467981678141069050118867 : Int) * 1) * (14105496591422827823878476166499679476430521158161909384425543552361034368422226442873603946449691018220108109580177384605785 : Int) = (14114817899817325970898020234280690318110730845113971234972685733899366801072726657673349587572898671688089787721246434724652 : Int) * 1 * 14105496591422827823878476166499679476430521158161909384425543552361034368422226442873603946449691018220108109580177384605785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082P05LogY ^ 2) * q11EdgeS004G001082P05LogH1)) = N3.frac (14114817899817325970898020234280690318110730845113971234972685733899366801072726657673349587572898671688089787721246434724652) (14105496591422827823878476166499679476430521158161909384425543552361034368422226442873603946449691018220108109580177384605785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14105496591422827823878476166499679476430521158161909384425543552361034368422226442873603946449691018220108109580177384605785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14105496591422827823878476166499679476430521158161909384425543552361034368422226442873603946449691018220108109580177384605785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14114817899817325970898020234280690318110730845113971234972685733899366801072726657673349587572898671688089787721246434724652 : Int) * 14105496591422827823878476166499679476430521158161909384425543552361034368422226442873603946449691018220108109580177384605785 = (14114817899817325970898020234280690318110730845113971234972685733899366801072726657673349587572898671688089787721246434724652 : Int) * 14105496591422827823878476166499679476430521158161909384425543552361034368422226442873603946449691018220108109580177384605785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082P05LogY ^ 2) * q11EdgeS004G001082P05LogH1)) = q11EdgeS004G001082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P05LogY ^ 2) 0 5 q11EdgeS004G001082P05LogH1 q11EdgeS004G001082P05LogH0 q11EdgeS004G001082P05LogH1_exact hBridge32
theorem q11EdgeS004G001082P05LogP0_exact : (q11EdgeS004G001082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G001082P05LogP0 := by
  have hBridge1 : q11EdgeS004G001082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G001082P05LogP1_exact : (q11EdgeS004G001082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G001082P05LogP1 := by
  have hBridge1 : q11EdgeS004G001082P05LogP1 = N3.frac (2621986072031897656849) (1324149522567875703414289) := rfl
  have hBridge2 : q11EdgeS004G001082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082P05LogY = N3.frac (51205332457) (1150716960233) := rfl
  have hInt4 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51205332457 : Int) * (51205332457 : Int) * (1324149522567875703414289 : Int) = (2621986072031897656849 : Int) * 1150716960233 * 1150716960233 := rfl
  have hBridge8 : (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) = N3.frac (2621986072031897656849) (1324149522567875703414289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P05LogY ^ 2) = (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) := pow_two q11EdgeS004G001082P05LogY
  have hBridge10 : (q11EdgeS004G001082P05LogY ^ 2) = N3.frac (2621986072031897656849) (1324149522567875703414289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2621986072031897656849 : Int) * (1324149522567875703414289 : Int) = (2621986072031897656849 : Int) * 1 * 1324149522567875703414289 := rfl
  have hBridge15 : (q11EdgeS004G001082P05LogP0 * (q11EdgeS004G001082P05LogY ^ 2)) = N3.frac (2621986072031897656849) (1324149522567875703414289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2621986072031897656849 : Int) * 1324149522567875703414289 = (2621986072031897656849 : Int) * 1324149522567875703414289 := rfl
  have hBridge19 : (q11EdgeS004G001082P05LogP0 * (q11EdgeS004G001082P05LogY ^ 2)) = q11EdgeS004G001082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P05LogY ^ 2) 0 q11EdgeS004G001082P05LogP0 q11EdgeS004G001082P05LogP1 q11EdgeS004G001082P05LogP0_exact hBridge19
theorem q11EdgeS004G001082P05LogP2_exact : (q11EdgeS004G001082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G001082P05LogP2 := by
  have hBridge1 : q11EdgeS004G001082P05LogP2 = N3.frac (6874810961929259607976044274768456556608801) (1753371958116733166785371909167989523411969375521) := rfl
  have hBridge2 : q11EdgeS004G001082P05LogP1 = N3.frac (2621986072031897656849) (1324149522567875703414289) := rfl
  have hBridge3 : q11EdgeS004G001082P05LogY = N3.frac (51205332457) (1150716960233) := rfl
  have hInt4 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51205332457 : Int) * (51205332457 : Int) * (1324149522567875703414289 : Int) = (2621986072031897656849 : Int) * 1150716960233 * 1150716960233 := rfl
  have hBridge8 : (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) = N3.frac (2621986072031897656849) (1324149522567875703414289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P05LogY ^ 2) = (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) := pow_two q11EdgeS004G001082P05LogY
  have hBridge10 : (q11EdgeS004G001082P05LogY ^ 2) = N3.frac (2621986072031897656849) (1324149522567875703414289) := hBridge9.trans hBridge8
  have hInt11 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1753371958116733166785371909167989523411969375521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2621986072031897656849 : Int) * (2621986072031897656849 : Int) * (1753371958116733166785371909167989523411969375521 : Int) = (6874810961929259607976044274768456556608801 : Int) * 1324149522567875703414289 * 1324149522567875703414289 := rfl
  have hBridge15 : (q11EdgeS004G001082P05LogP1 * (q11EdgeS004G001082P05LogY ^ 2)) = N3.frac (6874810961929259607976044274768456556608801) (1753371958116733166785371909167989523411969375521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1753371958116733166785371909167989523411969375521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1753371958116733166785371909167989523411969375521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6874810961929259607976044274768456556608801 : Int) * 1753371958116733166785371909167989523411969375521 = (6874810961929259607976044274768456556608801 : Int) * 1753371958116733166785371909167989523411969375521 := rfl
  have hBridge19 : (q11EdgeS004G001082P05LogP1 * (q11EdgeS004G001082P05LogY ^ 2)) = q11EdgeS004G001082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P05LogY ^ 2) 1 q11EdgeS004G001082P05LogP1 q11EdgeS004G001082P05LogP2 q11EdgeS004G001082P05LogP1_exact hBridge19
theorem q11EdgeS004G001082P05LogP3_exact : (q11EdgeS004G001082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G001082P05LogP3 := by
  have hBridge1 : q11EdgeS004G001082P05LogP3 = N3.frac (18025658590030731302350731324086090240054351070791743677431328049) (2321726641224173577062825608424903335096536196256274930365280246878219569) := rfl
  have hBridge2 : q11EdgeS004G001082P05LogP2 = N3.frac (6874810961929259607976044274768456556608801) (1753371958116733166785371909167989523411969375521) := rfl
  have hBridge3 : q11EdgeS004G001082P05LogY = N3.frac (51205332457) (1150716960233) := rfl
  have hInt4 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51205332457 : Int) * (51205332457 : Int) * (1324149522567875703414289 : Int) = (2621986072031897656849 : Int) * 1150716960233 * 1150716960233 := rfl
  have hBridge8 : (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) = N3.frac (2621986072031897656849) (1324149522567875703414289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P05LogY ^ 2) = (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) := pow_two q11EdgeS004G001082P05LogY
  have hBridge10 : (q11EdgeS004G001082P05LogY ^ 2) = N3.frac (2621986072031897656849) (1324149522567875703414289) := hBridge9.trans hBridge8
  have hInt11 : (1753371958116733166785371909167989523411969375521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2321726641224173577062825608424903335096536196256274930365280246878219569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6874810961929259607976044274768456556608801 : Int) * (2621986072031897656849 : Int) * (2321726641224173577062825608424903335096536196256274930365280246878219569 : Int) = (18025658590030731302350731324086090240054351070791743677431328049 : Int) * 1753371958116733166785371909167989523411969375521 * 1324149522567875703414289 := rfl
  have hBridge15 : (q11EdgeS004G001082P05LogP2 * (q11EdgeS004G001082P05LogY ^ 2)) = N3.frac (18025658590030731302350731324086090240054351070791743677431328049) (2321726641224173577062825608424903335096536196256274930365280246878219569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2321726641224173577062825608424903335096536196256274930365280246878219569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2321726641224173577062825608424903335096536196256274930365280246878219569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18025658590030731302350731324086090240054351070791743677431328049 : Int) * 2321726641224173577062825608424903335096536196256274930365280246878219569 = (18025658590030731302350731324086090240054351070791743677431328049 : Int) * 2321726641224173577062825608424903335096536196256274930365280246878219569 := rfl
  have hBridge19 : (q11EdgeS004G001082P05LogP2 * (q11EdgeS004G001082P05LogY ^ 2)) = q11EdgeS004G001082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P05LogY ^ 2) 2 q11EdgeS004G001082P05LogP2 q11EdgeS004G001082P05LogP3 q11EdgeS004G001082P05LogP2_exact hBridge19
theorem q11EdgeS004G001082P05LogP4_exact : (q11EdgeS004G001082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G001082P05LogP4 := by
  have hBridge1 : q11EdgeS004G001082P05LogP4 = N3.frac (47263025762262711798920067830214753233177538545625539660384493627506003375869350657601) (3074313223510107086433642852499893338682759890742179481651556102753111886116480099333162714021441) := rfl
  have hBridge2 : q11EdgeS004G001082P05LogP3 = N3.frac (18025658590030731302350731324086090240054351070791743677431328049) (2321726641224173577062825608424903335096536196256274930365280246878219569) := rfl
  have hBridge3 : q11EdgeS004G001082P05LogY = N3.frac (51205332457) (1150716960233) := rfl
  have hInt4 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51205332457 : Int) * (51205332457 : Int) * (1324149522567875703414289 : Int) = (2621986072031897656849 : Int) * 1150716960233 * 1150716960233 := rfl
  have hBridge8 : (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) = N3.frac (2621986072031897656849) (1324149522567875703414289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P05LogY ^ 2) = (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) := pow_two q11EdgeS004G001082P05LogY
  have hBridge10 : (q11EdgeS004G001082P05LogY ^ 2) = N3.frac (2621986072031897656849) (1324149522567875703414289) := hBridge9.trans hBridge8
  have hInt11 : (2321726641224173577062825608424903335096536196256274930365280246878219569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3074313223510107086433642852499893338682759890742179481651556102753111886116480099333162714021441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18025658590030731302350731324086090240054351070791743677431328049 : Int) * (2621986072031897656849 : Int) * (3074313223510107086433642852499893338682759890742179481651556102753111886116480099333162714021441 : Int) = (47263025762262711798920067830214753233177538545625539660384493627506003375869350657601 : Int) * 2321726641224173577062825608424903335096536196256274930365280246878219569 * 1324149522567875703414289 := rfl
  have hBridge15 : (q11EdgeS004G001082P05LogP3 * (q11EdgeS004G001082P05LogY ^ 2)) = N3.frac (47263025762262711798920067830214753233177538545625539660384493627506003375869350657601) (3074313223510107086433642852499893338682759890742179481651556102753111886116480099333162714021441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3074313223510107086433642852499893338682759890742179481651556102753111886116480099333162714021441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3074313223510107086433642852499893338682759890742179481651556102753111886116480099333162714021441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47263025762262711798920067830214753233177538545625539660384493627506003375869350657601 : Int) * 3074313223510107086433642852499893338682759890742179481651556102753111886116480099333162714021441 = (47263025762262711798920067830214753233177538545625539660384493627506003375869350657601 : Int) * 3074313223510107086433642852499893338682759890742179481651556102753111886116480099333162714021441 := rfl
  have hBridge19 : (q11EdgeS004G001082P05LogP3 * (q11EdgeS004G001082P05LogY ^ 2)) = q11EdgeS004G001082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P05LogY ^ 2) 3 q11EdgeS004G001082P05LogP3 q11EdgeS004G001082P05LogP4 q11EdgeS004G001082P05LogP3_exact hBridge19
theorem q11EdgeS004G001082P05LogP5_exact : (q11EdgeS004G001082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G001082P05LogP5 := by
  have hBridge1 : q11EdgeS004G001082P05LogP5 = N3.frac (123922995270737593319128585126868479558736468562482411923434586450230881525045232039284779047604609191559249) (4070850387135015244986573208225015721913570319815846864192076061287455806182460733874055973001353829212152412577251770449) := rfl
  have hBridge2 : q11EdgeS004G001082P05LogP4 = N3.frac (47263025762262711798920067830214753233177538545625539660384493627506003375869350657601) (3074313223510107086433642852499893338682759890742179481651556102753111886116480099333162714021441) := rfl
  have hBridge3 : q11EdgeS004G001082P05LogY = N3.frac (51205332457) (1150716960233) := rfl
  have hInt4 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51205332457 : Int) * (51205332457 : Int) * (1324149522567875703414289 : Int) = (2621986072031897656849 : Int) * 1150716960233 * 1150716960233 := rfl
  have hBridge8 : (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) = N3.frac (2621986072031897656849) (1324149522567875703414289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P05LogY ^ 2) = (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) := pow_two q11EdgeS004G001082P05LogY
  have hBridge10 : (q11EdgeS004G001082P05LogY ^ 2) = N3.frac (2621986072031897656849) (1324149522567875703414289) := hBridge9.trans hBridge8
  have hInt11 : (3074313223510107086433642852499893338682759890742179481651556102753111886116480099333162714021441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4070850387135015244986573208225015721913570319815846864192076061287455806182460733874055973001353829212152412577251770449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47263025762262711798920067830214753233177538545625539660384493627506003375869350657601 : Int) * (2621986072031897656849 : Int) * (4070850387135015244986573208225015721913570319815846864192076061287455806182460733874055973001353829212152412577251770449 : Int) = (123922995270737593319128585126868479558736468562482411923434586450230881525045232039284779047604609191559249 : Int) * 3074313223510107086433642852499893338682759890742179481651556102753111886116480099333162714021441 * 1324149522567875703414289 := rfl
  have hBridge15 : (q11EdgeS004G001082P05LogP4 * (q11EdgeS004G001082P05LogY ^ 2)) = N3.frac (123922995270737593319128585126868479558736468562482411923434586450230881525045232039284779047604609191559249) (4070850387135015244986573208225015721913570319815846864192076061287455806182460733874055973001353829212152412577251770449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4070850387135015244986573208225015721913570319815846864192076061287455806182460733874055973001353829212152412577251770449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4070850387135015244986573208225015721913570319815846864192076061287455806182460733874055973001353829212152412577251770449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123922995270737593319128585126868479558736468562482411923434586450230881525045232039284779047604609191559249 : Int) * 4070850387135015244986573208225015721913570319815846864192076061287455806182460733874055973001353829212152412577251770449 = (123922995270737593319128585126868479558736468562482411923434586450230881525045232039284779047604609191559249 : Int) * 4070850387135015244986573208225015721913570319815846864192076061287455806182460733874055973001353829212152412577251770449 := rfl
  have hBridge19 : (q11EdgeS004G001082P05LogP4 * (q11EdgeS004G001082P05LogY ^ 2)) = q11EdgeS004G001082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P05LogY ^ 2) 4 q11EdgeS004G001082P05LogP4 q11EdgeS004G001082P05LogP5 q11EdgeS004G001082P05LogP4_exact hBridge19
theorem q11EdgeS004G001082P05LogP6_exact : (q11EdgeS004G001082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G001082P05LogP6 := by
  have hBridge1 : q11EdgeS004G001082P05LogP6 = N3.frac (324924367604348692028401638982533184934907462380213692622440356366716875043038407252721514115209396632720807700203036231854146401) (5390414596570082413200311284287406853626327677427595542266346435511035412204986075915115838857138502409582854419665583899623377183937559374545761) := rfl
  have hBridge2 : q11EdgeS004G001082P05LogP5 = N3.frac (123922995270737593319128585126868479558736468562482411923434586450230881525045232039284779047604609191559249) (4070850387135015244986573208225015721913570319815846864192076061287455806182460733874055973001353829212152412577251770449) := rfl
  have hBridge3 : q11EdgeS004G001082P05LogY = N3.frac (51205332457) (1150716960233) := rfl
  have hInt4 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51205332457 : Int) * (51205332457 : Int) * (1324149522567875703414289 : Int) = (2621986072031897656849 : Int) * 1150716960233 * 1150716960233 := rfl
  have hBridge8 : (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) = N3.frac (2621986072031897656849) (1324149522567875703414289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P05LogY ^ 2) = (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) := pow_two q11EdgeS004G001082P05LogY
  have hBridge10 : (q11EdgeS004G001082P05LogY ^ 2) = N3.frac (2621986072031897656849) (1324149522567875703414289) := hBridge9.trans hBridge8
  have hInt11 : (4070850387135015244986573208225015721913570319815846864192076061287455806182460733874055973001353829212152412577251770449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5390414596570082413200311284287406853626327677427595542266346435511035412204986075915115838857138502409582854419665583899623377183937559374545761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123922995270737593319128585126868479558736468562482411923434586450230881525045232039284779047604609191559249 : Int) * (2621986072031897656849 : Int) * (5390414596570082413200311284287406853626327677427595542266346435511035412204986075915115838857138502409582854419665583899623377183937559374545761 : Int) = (324924367604348692028401638982533184934907462380213692622440356366716875043038407252721514115209396632720807700203036231854146401 : Int) * 4070850387135015244986573208225015721913570319815846864192076061287455806182460733874055973001353829212152412577251770449 * 1324149522567875703414289 := rfl
  have hBridge15 : (q11EdgeS004G001082P05LogP5 * (q11EdgeS004G001082P05LogY ^ 2)) = N3.frac (324924367604348692028401638982533184934907462380213692622440356366716875043038407252721514115209396632720807700203036231854146401) (5390414596570082413200311284287406853626327677427595542266346435511035412204986075915115838857138502409582854419665583899623377183937559374545761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5390414596570082413200311284287406853626327677427595542266346435511035412204986075915115838857138502409582854419665583899623377183937559374545761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5390414596570082413200311284287406853626327677427595542266346435511035412204986075915115838857138502409582854419665583899623377183937559374545761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (324924367604348692028401638982533184934907462380213692622440356366716875043038407252721514115209396632720807700203036231854146401 : Int) * 5390414596570082413200311284287406853626327677427595542266346435511035412204986075915115838857138502409582854419665583899623377183937559374545761 = (324924367604348692028401638982533184934907462380213692622440356366716875043038407252721514115209396632720807700203036231854146401 : Int) * 5390414596570082413200311284287406853626327677427595542266346435511035412204986075915115838857138502409582854419665583899623377183937559374545761 := rfl
  have hBridge19 : (q11EdgeS004G001082P05LogP5 * (q11EdgeS004G001082P05LogY ^ 2)) = q11EdgeS004G001082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P05LogY ^ 2) 5 q11EdgeS004G001082P05LogP5 q11EdgeS004G001082P05LogP6 q11EdgeS004G001082P05LogP5_exact hBridge19
def q11EdgeS004G001082P05LogPositive : QI := ⟨((107505197425 : Rat) / 137438953472), ((430020789701 : Rat) / 549755813888)⟩
theorem q11EdgeS004G001082P05LogPositive_exact : logPos q11EdgeS004G001082P05LogArgument q11EdgeS004G001082P05LogK = q11EdgeS004G001082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G001082P05LogArgument q11EdgeS004G001082P05LogK q11EdgeS004G001082P05LogDown q11EdgeS004G001082P05LogUp q11EdgeS004G001082P05LogY q11EdgeS004G001082P05LogH0 q11EdgeS004G001082P05LogP6 q11EdgeS004G001082P05LogPositive
    q11EdgeS004G001082P05LogDown_exact q11EdgeS004G001082P05LogUp_exact q11EdgeS004G001082P05LogY_exact q11EdgeS004G001082P05LogH0_exact q11EdgeS004G001082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P05LogDown = N3.frac (600961146345) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G001082P05LogUp = N3.frac (1201922292691) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G001082P05LogY = N3.frac (51205332457) (1150716960233) := rfl
  have hBridge7 : q11EdgeS004G001082P05LogH0 = N3.frac (14114817899817325970898020234280690318110730845113971234972685733899366801072726657673349587572898671688089787721246434724652) (14105496591422827823878476166499679476430521158161909384425543552361034368422226442873603946449691018220108109580177384605785) := rfl
  have hBridge8 : q11EdgeS004G001082P05LogP6 = N3.frac (324924367604348692028401638982533184934907462380213692622440356366716875043038407252721514115209396632720807700203036231854146401) (5390414596570082413200311284287406853626327677427595542266346435511035412204986075915115838857138502409582854419665583899623377183937559374545761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (600961146345 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 600961146344 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G001082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1150716960233 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1150716960232 rfl
  have hInt15 : (0 : Int) * 1150716960233 ≤ (51205332457 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51205332457 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G001082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14105496591422827823878476166499679476430521158161909384425543552361034368422226442873603946449691018220108109580177384605785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16231434160259019213898374386710649954886946276344062984493357709491641938586465416617505958692140960948325421972733785806501044226747905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51205332457 : Int) * (14114817899817325970898020234280690318110730845113971234972685733899366801072726657673349587572898671688089787721246434724652 : Int) * (16231434160259019213898374386710649954886946276344062984493357709491641938586465416617505958692140960948325421972733785806501044226747905 : Int) = (722753943130160695908573432939455775994321061063305471142311238318498112030717552741650295740454112206962330987532980132501754913629964 : Int) * 1150716960233 * 14105496591422827823878476166499679476430521158161909384425543552361034368422226442873603946449691018220108109580177384605785 := rfl
  have hBridge21 : (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogH0) = N3.frac (722753943130160695908573432939455775994321061063305471142311238318498112030717552741650295740454112206962330987532980132501754913629964) (16231434160259019213898374386710649954886946276344062984493357709491641938586465416617505958692140960948325421972733785806501044226747905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (16231434160259019213898374386710649954886946276344062984493357709491641938586465416617505958692140960948325421972733785806501044226747905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16231434160259019213898374386710649954886946276344062984493357709491641938586465416617505958692140960948325421972733785806501044226747905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (722753943130160695908573432939455775994321061063305471142311238318498112030717552741650295740454112206962330987532980132501754913629964 : Int) * (16231434160259019213898374386710649954886946276344062984493357709491641938586465416617505958692140960948325421972733785806501044226747905 : Int) = (1445507886260321391817146865878911551988642122126610942284622476636996224061435105483300591480908224413924661975065960265003509827259928 : Int) * 1 * 16231434160259019213898374386710649954886946276344062984493357709491641938586465416617505958692140960948325421972733785806501044226747905 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogH0)) = N3.frac (1445507886260321391817146865878911551988642122126610942284622476636996224061435105483300591480908224413924661975065960265003509827259928) (16231434160259019213898374386710649954886946276344062984493357709491641938586465416617505958692140960948325421972733785806501044226747905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5390414596570082413200311284287406853626327677427595542266346435511035412204986075915115838857138502409582854419665583899623377183937559374545761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6202841498960718262468155274384573110127018557828277711346911441926153435458939725163133071825758282245421128167352950001381638786646236037154250813075722313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51205332457 : Int) * (324924367604348692028401638982533184934907462380213692622440356366716875043038407252721514115209396632720807700203036231854146401 : Int) * (6202841498960718262468155274384573110127018557828277711346911441926153435458939725163133071825758282245421128167352950001381638786646236037154250813075722313 : Int) = (16637860266561155414267411610424302950627000515709062669435666626411294196170907826795365148305715354748845282750462056652908099997155037257 : Int) * 1150716960233 * 5390414596570082413200311284287406853626327677427595542266346435511035412204986075915115838857138502409582854419665583899623377183937559374545761 := rfl
  have hBridge31 : (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogP6) = N3.frac (16637860266561155414267411610424302950627000515709062669435666626411294196170907826795365148305715354748845282750462056652908099997155037257) (6202841498960718262468155274384573110127018557828277711346911441926153435458939725163133071825758282245421128167352950001381638786646236037154250813075722313) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1150716960233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (51205332457 : Int) * (51205332457 : Int) * (1324149522567875703414289 : Int) = (2621986072031897656849 : Int) * 1150716960233 * 1150716960233 := rfl
  have hBridge36 : (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) = N3.frac (2621986072031897656849) (1324149522567875703414289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G001082P05LogY ^ 2) = (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogY) := pow_two q11EdgeS004G001082P05LogY
  have hBridge38 : (q11EdgeS004G001082P05LogY ^ 2) = N3.frac (2621986072031897656849) (1324149522567875703414289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1324149522567875703414289 - (2621986072031897656849 : Int) * 1) * (1324149522567875703414289 : Int) = (1321527536495843805757440 : Int) * 1 * 1324149522567875703414289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G001082P05LogY ^ 2)) = N3.frac (1321527536495843805757440) (1324149522567875703414289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6202841498960718262468155274384573110127018557828277711346911441926153435458939725163133071825758282245421128167352950001381638786646236037154250813075722313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1324149522567875703414289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6190559076364094334904451665399511322492522965156040730865484412449057123973882881089577116217953701592369532251237077694287916878435536627691831148654100480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1321527536495843805757440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (16637860266561155414267411610424302950627000515709062669435666626411294196170907826795365148305715354748845282750462056652908099997155037257 : Int) * 1324149522567875703414289 * (6190559076364094334904451665399511322492522965156040730865484412449057123973882881089577116217953701592369532251237077694287916878435536627691831148654100480 : Int) = (16637860266561155414267411610424302950627000515709062669435666626411294196170907826795365148305715354748845282750462056652908099997155037257 : Int) * 6202841498960718262468155274384573110127018557828277711346911441926153435458939725163133071825758282245421128167352950001381638786646236037154250813075722313 * (1321527536495843805757440 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogP6) / ((1 : Rat) - (q11EdgeS004G001082P05LogY ^ 2))) = N3.frac (16637860266561155414267411610424302950627000515709062669435666626411294196170907826795365148305715354748845282750462056652908099997155037257) (6190559076364094334904451665399511322492522965156040730865484412449057123973882881089577116217953701592369532251237077694287916878435536627691831148654100480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6190559076364094334904451665399511322492522965156040730865484412449057123973882881089577116217953701592369532251237077694287916878435536627691831148654100480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3095279538182047167452225832699755661246261482578020365432742206224528561986941440544788558108976850796184766125618538847143958439217768313845915574327050240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (16637860266561155414267411610424302950627000515709062669435666626411294196170907826795365148305715354748845282750462056652908099997155037257 : Int) * (3095279538182047167452225832699755661246261482578020365432742206224528561986941440544788558108976850796184766125618538847143958439217768313845915574327050240 : Int) = (16637860266561155414267411610424302950627000515709062669435666626411294196170907826795365148305715354748845282750462056652908099997155037257 : Int) * 1 * 6190559076364094334904451665399511322492522965156040730865484412449057123973882881089577116217953701592369532251237077694287916878435536627691831148654100480 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogP6) / ((1 : Rat) - (q11EdgeS004G001082P05LogY ^ 2)))) = N3.frac (16637860266561155414267411610424302950627000515709062669435666626411294196170907826795365148305715354748845282750462056652908099997155037257) (3095279538182047167452225832699755661246261482578020365432742206224528561986941440544788558108976850796184766125618538847143958439217768313845915574327050240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G001082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G001082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G001082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G001082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1201922292691 : Int) * 549755813888 - (600961146345 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G001082P05LogUp - q11EdgeS004G001082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1201922292690 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (600961146345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1201922292690 : Int) = (1 : Int) * 1099511627776 * (600961146345 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G001082P05LogUp - q11EdgeS004G001082P05LogDown) / q11EdgeS004G001082P05LogDown) = N3.frac (1) (1201922292690) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (16231434160259019213898374386710649954886946276344062984493357709491641938586465416617505958692140960948325421972733785806501044226747905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3095279538182047167452225832699755661246261482578020365432742206224528561986941440544788558108976850796184766125618538847143958439217768313845915574327050240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (34048074920002518841974484159697312273708876308358224019760164268469814181856355845992674139198745358758032427381803927318583542831395451452305071317597552640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1445507886260321391817146865878911551988642122126610942284622476636996224061435105483300591480908224413924661975065960265003509827259928 : Int) * 3095279538182047167452225832699755661246261482578020365432742206224528561986941440544788558108976850796184766125618538847143958439217768313845915574327050240 - (16637860266561155414267411610424302950627000515709062669435666626411294196170907826795365148305715354748845282750462056652908099997155037257 : Int) * 16231434160259019213898374386710649954886946276344062984493357709491641938586465416617505958692140960948325421972733785806501044226747905) * (34048074920002518841974484159697312273708876308358224019760164268469814181856355845992674139198745358758032427381803927318583542831395451452305071317597552640 : Int) = (3032188057007804444081815056756827361948456442360632036983702109106548700260823471041521423427342115390323402748298140276388575782286754398336490360033955037 : Int) * 16231434160259019213898374386710649954886946276344062984493357709491641938586465416617505958692140960948325421972733785806501044226747905 * 3095279538182047167452225832699755661246261482578020365432742206224528561986941440544788558108976850796184766125618538847143958439217768313845915574327050240 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogP6) / ((1 : Rat) - (q11EdgeS004G001082P05LogY ^ 2))))) = N3.frac (3032188057007804444081815056756827361948456442360632036983702109106548700260823471041521423427342115390323402748298140276388575782286754398336490360033955037) (34048074920002518841974484159697312273708876308358224019760164268469814181856355845992674139198745358758032427381803927318583542831395451452305071317597552640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G001082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (34048074920002518841974484159697312273708876308358224019760164268469814181856355845992674139198745358758032427381803927318583542831395451452305071317597552640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3247077457428218731114815155000430323954475050769636537529007365080815714059482178305880941314577613712123148668461220485552171977176232476454264766464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3032188057007804444081815056756827361948456442360632036983702109106548700260823471041521423427342115390323402748298140276388575782286754398336490360033955037 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 34048074920002518841974484159697312273708876308358224019760164268469814181856355845992674139198745358758032427381803927318583542831395451452305071317597552640) * (3247077457428218731114815155000430323954475050769636537529007365080815714059482178305880941314577613712123148668461220485552171977176232476454264766464000000000000000000000 : Int) = (2539874571924336988299112541140982063109381576407731436228919096007763864419712185855093925981932128976863620806170411509953832947569634252759785973441405124771878117569613 : Int) * 34048074920002518841974484159697312273708876308358224019760164268469814181856355845992674139198745358758032427381803927318583542831395451452305071317597552640 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogP6) / ((1 : Rat) - (q11EdgeS004G001082P05LogY ^ 2))))) + ((q11EdgeS004G001082P05LogK : Rat) * L2.lo)) = N3.frac (2539874571924336988299112541140982063109381576407731436228919096007763864419712185855093925981932128976863620806170411509953832947569634252759785973441405124771878117569613) (3247077457428218731114815155000430323954475050769636537529007365080815714059482178305880941314577613712123148668461220485552171977176232476454264766464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (16231434160259019213898374386710649954886946276344062984493357709491641938586465416617505958692140960948325421972733785806501044226747905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3095279538182047167452225832699755661246261482578020365432742206224528561986941440544788558108976850796184766125618538847143958439217768313845915574327050240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4864010702857502691710640594242473181958410901194032002822880609781402025979479406570382019885535051251147489625971989616940506118770778778900724473942507520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1445507886260321391817146865878911551988642122126610942284622476636996224061435105483300591480908224413924661975065960265003509827259928 : Int) * 3095279538182047167452225832699755661246261482578020365432742206224528561986941440544788558108976850796184766125618538847143958439217768313845915574327050240 + (16637860266561155414267411610424302950627000515709062669435666626411294196170907826795365148305715354748845282750462056652908099997155037257 : Int) * 16231434160259019213898374386710649954886946276344062984493357709491641938586465416617505958692140960948325421972733785806501044226747905) * (4864010702857502691710640594242473181958410901194032002822880609781402025979479406570382019885535051251147489625971989616940506118770778778900724473942507520 : Int) = (433169722429686401444962988728892353690215981670756707253959064957989632549355607441427677026759186412622380782005134964426399470350285823187812899634967813 : Int) * 16231434160259019213898374386710649954886946276344062984493357709491641938586465416617505958692140960948325421972733785806501044226747905 * 3095279538182047167452225832699755661246261482578020365432742206224528561986941440544788558108976850796184766125618538847143958439217768313845915574327050240 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogP6) / ((1 : Rat) - (q11EdgeS004G001082P05LogY ^ 2))))) = N3.frac (433169722429686401444962988728892353690215981670756707253959064957989632549355607441427677026759186412622380782005134964426399470350285823187812899634967813) (4864010702857502691710640594242473181958410901194032002822880609781402025979479406570382019885535051251147489625971989616940506118770778778900724473942507520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4864010702857502691710640594242473181958410901194032002822880609781402025979479406570382019885535051251147489625971989616940506118770778778900724473942507520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1201922292690 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (34048074920002518841974484159697312273708876308358224019760164268469814181856355845992674139198745358758032427381803927318583542831395451452305071317597552640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((433169722429686401444962988728892353690215981670756707253959064957989632549355607441427677026759186412622380782005134964426399470350285823187812899634967813 : Int) * 1201922292690 + (1 : Int) * 4864010702857502691710640594242473181958410901194032002822880609781402025979479406570382019885535051251147489625971989616940506118770778778900724473942507520) * (34048074920002518841974484159697312273708876308358224019760164268469814181856355845992674139198745358758032427381803927318583542831395451452305071317597552640 : Int) = (3032188057036132826931701819301704668759404716828967882946533966792139745911874957095330489686913422311561388210592671946754006771691392648188968640723104547 : Int) * 4864010702857502691710640594242473181958410901194032002822880609781402025979479406570382019885535051251147489625971989616940506118770778778900724473942507520 * 1201922292690 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogP6) / ((1 : Rat) - (q11EdgeS004G001082P05LogY ^ 2))))) + ((q11EdgeS004G001082P05LogUp - q11EdgeS004G001082P05LogDown) / q11EdgeS004G001082P05LogDown)) = N3.frac (3032188057036132826931701819301704668759404716828967882946533966792139745911874957095330489686913422311561388210592671946754006771691392648188968640723104547) (34048074920002518841974484159697312273708876308358224019760164268469814181856355845992674139198745358758032427381803927318583542831395451452305071317597552640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G001082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (34048074920002518841974484159697312273708876308358224019760164268469814181856355845992674139198745358758032427381803927318583542831395451452305071317597552640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3247077457428218731114815155000430323954475050769636537529007365080815714059482178305880941314577613712123148668461220485552171977176232476454264766464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3032188057036132826931701819301704668759404716828967882946533966792139745911874957095330489686913422311561388210592671946754006771691392648188968640723104547 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 34048074920002518841974484159697312273708876308358224019760164268469814181856355845992674139198745358758032427381803927318583542831395451452305071317597552640) * (3247077457428218731114815155000430323954475050769636537529007365080815714059482178305880941314577613712123148668461220485552171977176232476454264766464000000000000000000000 : Int) = (2539874571927038593417285648046430960056567355848423685358838218130905083527417459514063698362897138930098356257057450411199280432233258270205451506842946354158427597179827 : Int) * 34048074920002518841974484159697312273708876308358224019760164268469814181856355845992674139198745358758032427381803927318583542831395451452305071317597552640 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogP6) / ((1 : Rat) - (q11EdgeS004G001082P05LogY ^ 2))))) + ((q11EdgeS004G001082P05LogUp - q11EdgeS004G001082P05LogDown) / q11EdgeS004G001082P05LogDown)) + ((q11EdgeS004G001082P05LogK : Rat) * L2.hi)) = N3.frac (2539874571927038593417285648046430960056567355848423685358838218130905083527417459514063698362897138930098356257057450411199280432233258270205451506842946354158427597179827) (3247077457428218731114815155000430323954475050769636537529007365080815714059482178305880941314577613712123148668461220485552171977176232476454264766464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3247077457428218731114815155000430323954475050769636537529007365080815714059482178305880941314577613712123148668461220485552171977176232476454264766464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (860041579400 : Int) * 3247077457428218731114815155000430323954475050769636537529007365080815714059482178305880941314577613712123148668461220485552171977176232476454264766464000000000000000000000 ≤ (2539874571924336988299112541140982063109381576407731436228919096007763864419712185855093925981932128976863620806170411509953832947569634252759785973441405124771878117569613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2697451077673147040511053019154520650956316819110306638169714341894076954615103941216611156047007447625255510111180022441600889169578514356461340052996089717639894624370688 rfl
  have hInt114 : (2539874571924336988299112541140982063109381576407731436228919096007763864419712185855093925981932128976863620806170411509953832947569634252759785973441405124771878117569613 : Int) * 1099511627776 < ((860041579400 : Int)+1) * 3247077457428218731114815155000430323954475050769636537529007365080815714059482178305880941314577613712123148668461220485552171977176232476454264766464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549626379755071690603762135845909672998158231659329899359293023186738759444378237089269785267570166086867638557281198043951282807597718119992924713467910282360105375629311 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogP6) / ((1 : Rat) - (q11EdgeS004G001082P05LogY ^ 2))))) + ((q11EdgeS004G001082P05LogK : Rat) * L2.lo))) = N3.frac (860041579400) 1099511627776 := root129_rdn_cert (860041579400 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3247077457428218731114815155000430323954475050769636537529007365080815714059482178305880941314577613712123148668461220485552171977176232476454264766464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((860041579402 : Int)-1) * 3247077457428218731114815155000430323954475050769636537529007365080815714059482178305880941314577613712123148668461220485552171977176232476454264766464000000000000000000000 < (2539874571927038593417285648046430960056567355848423685358838218130905083527417459514063698362897138930098356257057450411199280432233258270205451506842946354158427597179827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2420819861335413922353620670538003782116691461444563769484641916247360945389011696685775506113595446142673806851735279528074756429334614145994970636513313963832011760074751 rfl
  have hInt118 : (2539874571927038593417285648046430960056567355848423685358838218130905083527417459514063698362897138930098356257057450411199280432233258270205451506842946354158427597179827 : Int) * 1099511627776 ≤ (860041579402 : Int) * 3247077457428218731114815155000430323954475050769636537529007365080815714059482178305880941314577613712123148668461220485552171977176232476454264766464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 826257596092804808761194484462426541837783589325072768044365448833454768670470481620105435200982167569449341816725940957477415547841618330459294129950686036167988239925248 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogP6) / ((1 : Rat) - (q11EdgeS004G001082P05LogY ^ 2))))) + ((q11EdgeS004G001082P05LogUp - q11EdgeS004G001082P05LogDown) / q11EdgeS004G001082P05LogDown)) + ((q11EdgeS004G001082P05LogK : Rat) * L2.hi))) = N3.frac (860041579402) 1099511627776 := root129_rup_cert (860041579402 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G001082P05LogPositive.lo = N3.frac (107505197425) (137438953472) := rfl
  have hBridge121 : q11EdgeS004G001082P05LogPositive.hi = N3.frac (430020789701) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (860041579400 : Int) * 137438953472 = (107505197425 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogP6) / ((1 : Rat) - (q11EdgeS004G001082P05LogY ^ 2))))) + ((q11EdgeS004G001082P05LogK : Rat) * L2.lo))) = q11EdgeS004G001082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (860041579402 : Int) * 549755813888 = (430020789701 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082P05LogY * q11EdgeS004G001082P05LogP6) / ((1 : Rat) - (q11EdgeS004G001082P05LogY ^ 2))))) + ((q11EdgeS004G001082P05LogUp - q11EdgeS004G001082P05LogDown) / q11EdgeS004G001082P05LogDown)) + ((q11EdgeS004G001082P05LogK : Rat) * L2.hi))) = q11EdgeS004G001082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G001082P05LogValue : QI := ⟨((107505197425 : Rat) / 137438953472), ((430020789701 : Rat) / 549755813888)⟩
theorem q11EdgeS004G001082P05LogValue_exact : logI q11EdgeS004G001082P05LogArgument = q11EdgeS004G001082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G001082P05LogArgument q11EdgeS004G001082P05LogK q11EdgeS004G001082P05LogPositive q11EdgeS004G001082P05LogValue q11EdgeS004G001082P05LogK_exact q11EdgeS004G001082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P05LogArgument = N3.frac (15578547721956429309512846056384892326022329) (7125583104799800175482379784773771506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7125583104799800175482379784773771506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7125583104799800175482379784773771506249999 rfl
  have hInt7 : (0 : Int) * 7125583104799800175482379784773771506250000 < (15578547721956429309512846056384892326022329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15578547721956429309512846056384892326022328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G001082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082P05LogPositive.lo = N3.frac (107505197425) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G001082P05LogPositive.hi = N3.frac (430020789701) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G001082P05LogValue.lo = N3.frac (107505197425) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G001082P05LogValue.hi = N3.frac (430020789701) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (107505197425 : Int) * 137438953472 = (107505197425 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G001082P05LogPositive.lo = q11EdgeS004G001082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (430020789701 : Int) * 549755813888 = (430020789701 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G001082P05LogPositive.hi = q11EdgeS004G001082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G001082P05AtanMagnitude : Rat := ((3654852868275381366677 : Rat) / 1490167182975000000000)
def q11EdgeS004G001082P05AtanReduced : Rat := ((1490167182975000000000 : Rat) / 3654852868275381366677)
def q11EdgeS004G001082P05AtanRatio : Rat := ((-674518502325381366677 : Rat) / 8799872919525762733354)
def q11EdgeS004G001082P05AtanDown : Rat := ((-84278596207 : Rat) / 1099511627776)
def q11EdgeS004G001082P05AtanUp : Rat := ((-42139298103 : Rat) / 549755813888)
def q11EdgeS004G001082P05AtanIndex : Nat := 2
theorem q11EdgeS004G001082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G001082P05AtanArgument = q11EdgeS004G001082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G001082P05AtanArgument = N3.frac (3654852868275381366677) (1490167182975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1490167182975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1490167182974999999999 rfl
  have hInt5 : (0 : Int) * 1490167182975000000000 ≤ (3654852868275381366677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3654852868275381366677 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G001082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G001082P05AtanMagnitude = N3.frac (3654852868275381366677) (1490167182975000000000) := rfl
  have hInt8 : (1490167182975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1490167182975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3654852868275381366677 : Int) * 1490167182975000000000 = (3654852868275381366677 : Int) * 1490167182975000000000 := rfl
  have hBridge11 : q11EdgeS004G001082P05AtanArgument = q11EdgeS004G001082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G001082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G001082P05AtanMagnitude = q11EdgeS004G001082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G001082P05AtanMagnitude = N3.frac (3654852868275381366677) (1490167182975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1490167182975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1490167182974999999999 rfl
  have hInt5 : (1 : Int) * 1490167182975000000000 < (3654852868275381366677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2164685685300381366676 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G001082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1490167182975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3654852868275381366677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3654852868275381366677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1490167182975000000000 * (3654852868275381366677 : Int) = (1490167182975000000000 : Int) * 1 * (3654852868275381366677 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G001082P05AtanMagnitude) = N3.frac (1490167182975000000000) (3654852868275381366677) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G001082P05AtanReduced = N3.frac (1490167182975000000000) (3654852868275381366677) := rfl
  have hInt14 : (3654852868275381366677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3654852868275381366677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1490167182975000000000 : Int) * 3654852868275381366677 = (1490167182975000000000 : Int) * 3654852868275381366677 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G001082P05AtanMagnitude) = q11EdgeS004G001082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G001082P05AtanIndex_exact : atIdx q11EdgeS004G001082P05AtanReduced = q11EdgeS004G001082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G001082P05AtanReduced = N3.frac (1490167182975000000000) (3654852868275381366677) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3654852868275381366677 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3654852868275381366676 rfl
  have hInt12 : (1 : Int) * 3654852868275381366677 ≤ (1490167182975000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8266484595524618633323 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G001082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3654852868275381366677 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3654852868275381366676 rfl
  have hInt24 : (3 : Int) * 3654852868275381366677 ≤ (1490167182975000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956778858973855899969 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G001082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (3654852868275381366677 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3654852868275381366676 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1490167182975000000000 : Int) * 8 < (5 : Int) * 3654852868275381366677 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6352926877576906833384 rfl
  have hBridge37 : q11EdgeS004G001082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G001082P05AtanIndex]
theorem q11EdgeS004G001082P05AtanRatio_exact : (q11EdgeS004G001082P05AtanReduced - (q11EdgeS004G001082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G001082P05AtanReduced * ((q11EdgeS004G001082P05AtanIndex : Rat) / 4)) = q11EdgeS004G001082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G001082P05AtanReduced = N3.frac (1490167182975000000000) (3654852868275381366677) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G001082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G001082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G001082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G001082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3654852868275381366677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7309705736550762733354 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1490167182975000000000 : Int) * 2 - (1 : Int) * 3654852868275381366677) * (7309705736550762733354 : Int) = (-674518502325381366677 : Int) * 3654852868275381366677 * 2 := rfl
  have hBridge16 : (q11EdgeS004G001082P05AtanReduced - ((q11EdgeS004G001082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-674518502325381366677) (7309705736550762733354) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3654852868275381366677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3654852868275381366677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1490167182975000000000 : Int) * (1 : Int) * (3654852868275381366677 : Int) = (745083591487500000000 : Int) * 3654852868275381366677 * 2 := rfl
  have hBridge22 : (q11EdgeS004G001082P05AtanReduced * ((q11EdgeS004G001082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (745083591487500000000) (3654852868275381366677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3654852868275381366677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3654852868275381366677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3654852868275381366677 + (745083591487500000000 : Int) * 1) * (3654852868275381366677 : Int) = (4399936459762881366677 : Int) * 1 * 3654852868275381366677 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G001082P05AtanReduced * ((q11EdgeS004G001082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4399936459762881366677) (3654852868275381366677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7309705736550762733354 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3654852868275381366677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8799872919525762733354 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4399936459762881366677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-674518502325381366677 : Int) * 3654852868275381366677 * (8799872919525762733354 : Int) = (-674518502325381366677 : Int) * 7309705736550762733354 * (4399936459762881366677 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082P05AtanReduced - ((q11EdgeS004G001082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082P05AtanReduced * ((q11EdgeS004G001082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-674518502325381366677) (8799872919525762733354) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G001082P05AtanRatio = N3.frac (-674518502325381366677) (8799872919525762733354) := rfl
  have hInt35 : (8799872919525762733354 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8799872919525762733354 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-674518502325381366677 : Int) * 8799872919525762733354 = (-674518502325381366677 : Int) * 8799872919525762733354 := rfl
  have hBridge38 : ((q11EdgeS004G001082P05AtanReduced - ((q11EdgeS004G001082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082P05AtanReduced * ((q11EdgeS004G001082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G001082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G001082P05AtanDown_exact : rdn q11EdgeS004G001082P05AtanRatio = q11EdgeS004G001082P05AtanDown := by
  have hBridge1 : q11EdgeS004G001082P05AtanRatio = N3.frac (-674518502325381366677) (8799872919525762733354) := rfl
  have hInt2 : 0 < (8799872919525762733354 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-84278596207 : Int) * 8799872919525762733354 ≤ (-674518502325381366677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 816255663022582767926 rfl
  have hInt4 : (-674518502325381366677 : Int) * 1099511627776 < ((-84278596207 : Int)+1) * 8799872919525762733354 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7983617256503179965427 rfl
  have hBridge5 : (rdn q11EdgeS004G001082P05AtanRatio) = N3.frac (-84278596207) 1099511627776 := root129_rdn_cert (-84278596207 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082P05AtanDown = N3.frac (-84278596207) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-84278596207 : Int) * 1099511627776 = (-84278596207 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G001082P05AtanRatio) = q11EdgeS004G001082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G001082P05AtanUp_exact : rup q11EdgeS004G001082P05AtanRatio = q11EdgeS004G001082P05AtanUp := by
  have hBridge1 : q11EdgeS004G001082P05AtanRatio = N3.frac (-674518502325381366677) (8799872919525762733354) := rfl
  have hInt2 : 0 < (8799872919525762733354 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-84278596206 : Int)-1) * 8799872919525762733354 < (-674518502325381366677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 816255663022582767925 rfl
  have hInt4 : (-674518502325381366677 : Int) * 1099511627776 ≤ (-84278596206 : Int) * 8799872919525762733354 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7983617256503179965428 rfl
  have hBridge5 : (rup q11EdgeS004G001082P05AtanRatio) = N3.frac (-84278596206) 1099511627776 := root129_rup_cert (-84278596206 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082P05AtanUp = N3.frac (-42139298103) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-84278596206 : Int) * 549755813888 = (-42139298103 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G001082P05AtanRatio) = q11EdgeS004G001082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G001082P05AtanH0 : Rat := ((8930034071663291894769449571741238691984793870571656044222070626652736399322771116415849050856773734657450626945250286005733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G001082P05AtanH1 : Rat := ((2458404412755506368381331373086912547161606755614190089152050253309986600903677297671540015891232443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G001082P05AtanH2 : Rat := ((1219309852405330235478348619674923569034902258449636584199408522353053186213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G001082P05AtanH3 : Rat := ((144030652501781511758584233941076034589973134013439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G001082P05AtanH4 : Rat := ((13234258079753317928686295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G001082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082P05AtanP1 : Rat := ((7102881778622554786849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G001082P05AtanP2 : Rat := ((50450929561088307387020446737672603823348801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G001082P05AtanP3 : Rat := ((358346988294024144087367569176226990194653854852639913255934718049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G001082P05AtanP4 : Rat := ((2545296293577894032245576846252747940107412795048946458688200784689808099101254108137601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G001082P05AtanP5 : Rat := ((18078938664849948336767987749170305152557906842911304610300603322289185553086994005356902779294767786917209249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G001082P05AtanP6 : Rat := ((128412564019397476952422551832674251769554429205187188108429792208572320422606306532184662864529469178370302219460359376821126366401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G001082P05AtanH6_exact : hsum (-q11EdgeS004G001082P05AtanDown ^ 2) 6 0 = q11EdgeS004G001082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G001082P05AtanDown = N3.frac (-84278596207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84278596207 : Int) * (-84278596207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7102881778622554786849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P05AtanDown ^ 2) = (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) := pow_two q11EdgeS004G001082P05AtanDown
  have hBridge8 : (q11EdgeS004G001082P05AtanDown ^ 2) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P05AtanDown ^ 2)) = N3.frac (-7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G001082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G001082P05AtanH5_exact : hsum (-q11EdgeS004G001082P05AtanDown ^ 2) 5 1 = q11EdgeS004G001082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G001082P05AtanDown = N3.frac (-84278596207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84278596207 : Int) * (-84278596207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7102881778622554786849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P05AtanDown ^ 2) = (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) := pow_two q11EdgeS004G001082P05AtanDown
  have hBridge8 : (q11EdgeS004G001082P05AtanDown ^ 2) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P05AtanDown ^ 2)) = N3.frac (-7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7102881778622554786849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P05AtanDown ^ 2)) * q11EdgeS004G001082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082P05AtanDown ^ 2)) * q11EdgeS004G001082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082P05AtanDown ^ 2)) * q11EdgeS004G001082P05AtanH6)) = q11EdgeS004G001082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P05AtanDown ^ 2) 5 0 q11EdgeS004G001082P05AtanH6 q11EdgeS004G001082P05AtanH5 q11EdgeS004G001082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a1e8446e770dcc96 : q11EdgeS004G001082P05AtanH4 = N3.frac (13234258079753317928686295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G001082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P05AtanH4_exact : hsum (-q11EdgeS004G001082P05AtanDown ^ 2) 4 2 = q11EdgeS004G001082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G001082P05AtanDown = N3.frac (-84278596207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84278596207 : Int) * (-84278596207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7102881778622554786849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P05AtanDown ^ 2) = (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) := pow_two q11EdgeS004G001082P05AtanDown
  have hBridge8 : (q11EdgeS004G001082P05AtanDown ^ 2) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P05AtanDown ^ 2)) = N3.frac (-7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P05AtanH4 = N3.frac (13234258079753317928686295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a1e8446e770dcc96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7102881778622554786849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7102881778622554786849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P05AtanDown ^ 2)) * q11EdgeS004G001082P05AtanH5) = N3.frac (-7102881778622554786849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7102881778622554786849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13234258079753317928686295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082P05AtanDown ^ 2)) * q11EdgeS004G001082P05AtanH5)) = N3.frac (13234258079753317928686295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13234258079753317928686295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13234258079753317928686295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082P05AtanDown ^ 2)) * q11EdgeS004G001082P05AtanH5)) = q11EdgeS004G001082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P05AtanDown ^ 2) 4 1 q11EdgeS004G001082P05AtanH5 q11EdgeS004G001082P05AtanH4 q11EdgeS004G001082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_26257fbaceaeffbb : q11EdgeS004G001082P05AtanH3 = N3.frac (144030652501781511758584233941076034589973134013439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G001082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P05AtanH3_exact : hsum (-q11EdgeS004G001082P05AtanDown ^ 2) 3 3 = q11EdgeS004G001082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G001082P05AtanDown = N3.frac (-84278596207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84278596207 : Int) * (-84278596207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7102881778622554786849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P05AtanDown ^ 2) = (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) := pow_two q11EdgeS004G001082P05AtanDown
  have hBridge8 : (q11EdgeS004G001082P05AtanDown ^ 2) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P05AtanDown ^ 2)) = N3.frac (-7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P05AtanH3 = N3.frac (144030652501781511758584233941076034589973134013439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_26257fbaceaeffbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P05AtanH4 = N3.frac (13234258079753317928686295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a1e8446e770dcc96
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7102881778622554786849 : Int) * (13234258079753317928686295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-94001370568268163368652071119426336566312534455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P05AtanDown ^ 2)) * q11EdgeS004G001082P05AtanH4) = N3.frac (-94001370568268163368652071119426336566312534455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-94001370568268163368652071119426336566312534455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144030652501781511758584233941076034589973134013439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082P05AtanDown ^ 2)) * q11EdgeS004G001082P05AtanH4)) = N3.frac (144030652501781511758584233941076034589973134013439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144030652501781511758584233941076034589973134013439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144030652501781511758584233941076034589973134013439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082P05AtanDown ^ 2)) * q11EdgeS004G001082P05AtanH4)) = q11EdgeS004G001082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P05AtanDown ^ 2) 3 2 q11EdgeS004G001082P05AtanH4 q11EdgeS004G001082P05AtanH3 q11EdgeS004G001082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f4254eb50600591b : q11EdgeS004G001082P05AtanH2 = N3.frac (1219309852405330235478348619674923569034902258449636584199408522353053186213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G001082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P05AtanH2_exact : hsum (-q11EdgeS004G001082P05AtanDown ^ 2) 2 4 = q11EdgeS004G001082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G001082P05AtanDown = N3.frac (-84278596207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84278596207 : Int) * (-84278596207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7102881778622554786849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P05AtanDown ^ 2) = (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) := pow_two q11EdgeS004G001082P05AtanDown
  have hBridge8 : (q11EdgeS004G001082P05AtanDown ^ 2) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P05AtanDown ^ 2)) = N3.frac (-7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P05AtanH2 = N3.frac (1219309852405330235478348619674923569034902258449636584199408522353053186213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f4254eb50600591b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P05AtanH3 = N3.frac (144030652501781511758584233941076034589973134013439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_26257fbaceaeffbb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7102881778622554786849 : Int) * (144030652501781511758584233941076034589973134013439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1023032697218020984575309667983792486708816417033470755772915028546463711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P05AtanDown ^ 2)) * q11EdgeS004G001082P05AtanH3) = N3.frac (-1023032697218020984575309667983792486708816417033470755772915028546463711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1023032697218020984575309667983792486708816417033470755772915028546463711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219309852405330235478348619674923569034902258449636584199408522353053186213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082P05AtanDown ^ 2)) * q11EdgeS004G001082P05AtanH3)) = N3.frac (1219309852405330235478348619674923569034902258449636584199408522353053186213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219309852405330235478348619674923569034902258449636584199408522353053186213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219309852405330235478348619674923569034902258449636584199408522353053186213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082P05AtanDown ^ 2)) * q11EdgeS004G001082P05AtanH3)) = q11EdgeS004G001082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P05AtanDown ^ 2) 2 3 q11EdgeS004G001082P05AtanH3 q11EdgeS004G001082P05AtanH2 q11EdgeS004G001082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_66543fa3f7d3440c : q11EdgeS004G001082P05AtanH1 = N3.frac (2458404412755506368381331373086912547161606755614190089152050253309986600903677297671540015891232443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G001082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P05AtanH1_exact : hsum (-q11EdgeS004G001082P05AtanDown ^ 2) 1 5 = q11EdgeS004G001082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G001082P05AtanDown = N3.frac (-84278596207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84278596207 : Int) * (-84278596207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7102881778622554786849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P05AtanDown ^ 2) = (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) := pow_two q11EdgeS004G001082P05AtanDown
  have hBridge8 : (q11EdgeS004G001082P05AtanDown ^ 2) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P05AtanDown ^ 2)) = N3.frac (-7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P05AtanH1 = N3.frac (2458404412755506368381331373086912547161606755614190089152050253309986600903677297671540015891232443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_66543fa3f7d3440c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P05AtanH2 = N3.frac (1219309852405330235478348619674923569034902258449636584199408522353053186213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f4254eb50600591b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7102881778622554786849 : Int) * (1219309852405330235478348619674923569034902258449636584199408522353053186213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-8660613733144776784918697538920145204516967707743860136782803724677182372962537604981194520512837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P05AtanDown ^ 2)) * q11EdgeS004G001082P05AtanH2) = N3.frac (-8660613733144776784918697538920145204516967707743860136782803724677182372962537604981194520512837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-8660613733144776784918697538920145204516967707743860136782803724677182372962537604981194520512837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2458404412755506368381331373086912547161606755614190089152050253309986600903677297671540015891232443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082P05AtanDown ^ 2)) * q11EdgeS004G001082P05AtanH2)) = N3.frac (2458404412755506368381331373086912547161606755614190089152050253309986600903677297671540015891232443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2458404412755506368381331373086912547161606755614190089152050253309986600903677297671540015891232443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2458404412755506368381331373086912547161606755614190089152050253309986600903677297671540015891232443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082P05AtanDown ^ 2)) * q11EdgeS004G001082P05AtanH2)) = q11EdgeS004G001082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P05AtanDown ^ 2) 1 4 q11EdgeS004G001082P05AtanH2 q11EdgeS004G001082P05AtanH1 q11EdgeS004G001082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dbfa1dd274b15e91 : q11EdgeS004G001082P05AtanH0 = N3.frac (8930034071663291894769449571741238691984793870571656044222070626652736399322771116415849050856773734657450626945250286005733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G001082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P05AtanH0_exact : hsum (-q11EdgeS004G001082P05AtanDown ^ 2) 0 6 = q11EdgeS004G001082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G001082P05AtanDown = N3.frac (-84278596207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84278596207 : Int) * (-84278596207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7102881778622554786849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P05AtanDown ^ 2) = (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) := pow_two q11EdgeS004G001082P05AtanDown
  have hBridge8 : (q11EdgeS004G001082P05AtanDown ^ 2) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P05AtanDown ^ 2)) = N3.frac (-7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P05AtanH0 = N3.frac (8930034071663291894769449571741238691984793870571656044222070626652736399322771116415849050856773734657450626945250286005733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dbfa1dd274b15e91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P05AtanH1 = N3.frac (2458404412755506368381331373086912547161606755614190089152050253309986600903677297671540015891232443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_66543fa3f7d3440c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7102881778622554786849 : Int) * (2458404412755506368381331373086912547161606755614190089152050253309986600903677297671540015891232443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-17461755907846368388310359249197452567636701581603427736164043760607610965583622975872098258903851267953863940319778542107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P05AtanDown ^ 2)) * q11EdgeS004G001082P05AtanH1) = N3.frac (-17461755907846368388310359249197452567636701581603427736164043760607610965583622975872098258903851267953863940319778542107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-17461755907846368388310359249197452567636701581603427736164043760607610965583622975872098258903851267953863940319778542107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8930034071663291894769449571741238691984793870571656044222070626652736399322771116415849050856773734657450626945250286005733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082P05AtanDown ^ 2)) * q11EdgeS004G001082P05AtanH1)) = N3.frac (8930034071663291894769449571741238691984793870571656044222070626652736399322771116415849050856773734657450626945250286005733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8930034071663291894769449571741238691984793870571656044222070626652736399322771116415849050856773734657450626945250286005733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8930034071663291894769449571741238691984793870571656044222070626652736399322771116415849050856773734657450626945250286005733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082P05AtanDown ^ 2)) * q11EdgeS004G001082P05AtanH1)) = q11EdgeS004G001082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P05AtanDown ^ 2) 0 5 q11EdgeS004G001082P05AtanH1 q11EdgeS004G001082P05AtanH0 q11EdgeS004G001082P05AtanH1_exact hBridge33
theorem q11EdgeS004G001082P05AtanP0_exact : (q11EdgeS004G001082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G001082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G001082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7fd81b1b6d4414d0 : q11EdgeS004G001082P05AtanP1 = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G001082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P05AtanP1_exact : (q11EdgeS004G001082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G001082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G001082P05AtanP1 = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7fd81b1b6d4414d0
  have hBridge2 : q11EdgeS004G001082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082P05AtanDown = N3.frac (-84278596207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84278596207 : Int) * (-84278596207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7102881778622554786849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P05AtanDown ^ 2) = (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) := pow_two q11EdgeS004G001082P05AtanDown
  have hBridge10 : (q11EdgeS004G001082P05AtanDown ^ 2) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7102881778622554786849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7102881778622554786849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P05AtanP0 * (q11EdgeS004G001082P05AtanDown ^ 2)) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7102881778622554786849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7102881778622554786849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P05AtanP0 * (q11EdgeS004G001082P05AtanDown ^ 2)) = q11EdgeS004G001082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P05AtanDown ^ 2) 0 q11EdgeS004G001082P05AtanP0 q11EdgeS004G001082P05AtanP1 q11EdgeS004G001082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2844c03740649190 : q11EdgeS004G001082P05AtanP2 = N3.frac (50450929561088307387020446737672603823348801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G001082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P05AtanP2_exact : (q11EdgeS004G001082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G001082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G001082P05AtanP2 = N3.frac (50450929561088307387020446737672603823348801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2844c03740649190
  have hBridge2 : q11EdgeS004G001082P05AtanP1 = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7fd81b1b6d4414d0
  have hBridge3 : q11EdgeS004G001082P05AtanDown = N3.frac (-84278596207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84278596207 : Int) * (-84278596207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7102881778622554786849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P05AtanDown ^ 2) = (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) := pow_two q11EdgeS004G001082P05AtanDown
  have hBridge10 : (q11EdgeS004G001082P05AtanDown ^ 2) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7102881778622554786849 : Int) * (7102881778622554786849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (50450929561088307387020446737672603823348801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P05AtanP1 * (q11EdgeS004G001082P05AtanDown ^ 2)) = N3.frac (50450929561088307387020446737672603823348801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50450929561088307387020446737672603823348801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (50450929561088307387020446737672603823348801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P05AtanP1 * (q11EdgeS004G001082P05AtanDown ^ 2)) = q11EdgeS004G001082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P05AtanDown ^ 2) 1 q11EdgeS004G001082P05AtanP1 q11EdgeS004G001082P05AtanP2 q11EdgeS004G001082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c0bad06aca854629 : q11EdgeS004G001082P05AtanP3 = N3.frac (358346988294024144087367569176226990194653854852639913255934718049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G001082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P05AtanP3_exact : (q11EdgeS004G001082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G001082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G001082P05AtanP3 = N3.frac (358346988294024144087367569176226990194653854852639913255934718049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c0bad06aca854629
  have hBridge2 : q11EdgeS004G001082P05AtanP2 = N3.frac (50450929561088307387020446737672603823348801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2844c03740649190
  have hBridge3 : q11EdgeS004G001082P05AtanDown = N3.frac (-84278596207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84278596207 : Int) * (-84278596207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7102881778622554786849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P05AtanDown ^ 2) = (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) := pow_two q11EdgeS004G001082P05AtanDown
  have hBridge10 : (q11EdgeS004G001082P05AtanDown ^ 2) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50450929561088307387020446737672603823348801 : Int) * (7102881778622554786849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (358346988294024144087367569176226990194653854852639913255934718049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P05AtanP2 * (q11EdgeS004G001082P05AtanDown ^ 2)) = N3.frac (358346988294024144087367569176226990194653854852639913255934718049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (358346988294024144087367569176226990194653854852639913255934718049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (358346988294024144087367569176226990194653854852639913255934718049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P05AtanP2 * (q11EdgeS004G001082P05AtanDown ^ 2)) = q11EdgeS004G001082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P05AtanDown ^ 2) 2 q11EdgeS004G001082P05AtanP2 q11EdgeS004G001082P05AtanP3 q11EdgeS004G001082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_232d22efc1b66eb6 : q11EdgeS004G001082P05AtanP4 = N3.frac (2545296293577894032245576846252747940107412795048946458688200784689808099101254108137601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G001082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P05AtanP4_exact : (q11EdgeS004G001082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G001082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G001082P05AtanP4 = N3.frac (2545296293577894032245576846252747940107412795048946458688200784689808099101254108137601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_232d22efc1b66eb6
  have hBridge2 : q11EdgeS004G001082P05AtanP3 = N3.frac (358346988294024144087367569176226990194653854852639913255934718049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c0bad06aca854629
  have hBridge3 : q11EdgeS004G001082P05AtanDown = N3.frac (-84278596207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84278596207 : Int) * (-84278596207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7102881778622554786849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P05AtanDown ^ 2) = (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) := pow_two q11EdgeS004G001082P05AtanDown
  have hBridge10 : (q11EdgeS004G001082P05AtanDown ^ 2) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (358346988294024144087367569176226990194653854852639913255934718049 : Int) * (7102881778622554786849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2545296293577894032245576846252747940107412795048946458688200784689808099101254108137601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P05AtanP3 * (q11EdgeS004G001082P05AtanDown ^ 2)) = N3.frac (2545296293577894032245576846252747940107412795048946458688200784689808099101254108137601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2545296293577894032245576846252747940107412795048946458688200784689808099101254108137601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2545296293577894032245576846252747940107412795048946458688200784689808099101254108137601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P05AtanP3 * (q11EdgeS004G001082P05AtanDown ^ 2)) = q11EdgeS004G001082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P05AtanDown ^ 2) 3 q11EdgeS004G001082P05AtanP3 q11EdgeS004G001082P05AtanP4 q11EdgeS004G001082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_72afe3c17dbfc36f : q11EdgeS004G001082P05AtanP5 = N3.frac (18078938664849948336767987749170305152557906842911304610300603322289185553086994005356902779294767786917209249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G001082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P05AtanP5_exact : (q11EdgeS004G001082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G001082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G001082P05AtanP5 = N3.frac (18078938664849948336767987749170305152557906842911304610300603322289185553086994005356902779294767786917209249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72afe3c17dbfc36f
  have hBridge2 : q11EdgeS004G001082P05AtanP4 = N3.frac (2545296293577894032245576846252747940107412795048946458688200784689808099101254108137601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_232d22efc1b66eb6
  have hBridge3 : q11EdgeS004G001082P05AtanDown = N3.frac (-84278596207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84278596207 : Int) * (-84278596207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7102881778622554786849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P05AtanDown ^ 2) = (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) := pow_two q11EdgeS004G001082P05AtanDown
  have hBridge10 : (q11EdgeS004G001082P05AtanDown ^ 2) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2545296293577894032245576846252747940107412795048946458688200784689808099101254108137601 : Int) * (7102881778622554786849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (18078938664849948336767987749170305152557906842911304610300603322289185553086994005356902779294767786917209249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P05AtanP4 * (q11EdgeS004G001082P05AtanDown ^ 2)) = N3.frac (18078938664849948336767987749170305152557906842911304610300603322289185553086994005356902779294767786917209249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18078938664849948336767987749170305152557906842911304610300603322289185553086994005356902779294767786917209249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (18078938664849948336767987749170305152557906842911304610300603322289185553086994005356902779294767786917209249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P05AtanP4 * (q11EdgeS004G001082P05AtanDown ^ 2)) = q11EdgeS004G001082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P05AtanDown ^ 2) 4 q11EdgeS004G001082P05AtanP4 q11EdgeS004G001082P05AtanP5 q11EdgeS004G001082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_295421b99153f38f : q11EdgeS004G001082P05AtanP6 = N3.frac (128412564019397476952422551832674251769554429205187188108429792208572320422606306532184662864529469178370302219460359376821126366401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G001082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P05AtanP6_exact : (q11EdgeS004G001082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G001082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G001082P05AtanP6 = N3.frac (128412564019397476952422551832674251769554429205187188108429792208572320422606306532184662864529469178370302219460359376821126366401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_295421b99153f38f
  have hBridge2 : q11EdgeS004G001082P05AtanP5 = N3.frac (18078938664849948336767987749170305152557906842911304610300603322289185553086994005356902779294767786917209249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72afe3c17dbfc36f
  have hBridge3 : q11EdgeS004G001082P05AtanDown = N3.frac (-84278596207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84278596207 : Int) * (-84278596207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7102881778622554786849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P05AtanDown ^ 2) = (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanDown) := pow_two q11EdgeS004G001082P05AtanDown
  have hBridge10 : (q11EdgeS004G001082P05AtanDown ^ 2) = N3.frac (7102881778622554786849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18078938664849948336767987749170305152557906842911304610300603322289185553086994005356902779294767786917209249 : Int) * (7102881778622554786849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (128412564019397476952422551832674251769554429205187188108429792208572320422606306532184662864529469178370302219460359376821126366401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P05AtanP5 * (q11EdgeS004G001082P05AtanDown ^ 2)) = N3.frac (128412564019397476952422551832674251769554429205187188108429792208572320422606306532184662864529469178370302219460359376821126366401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (128412564019397476952422551832674251769554429205187188108429792208572320422606306532184662864529469178370302219460359376821126366401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (128412564019397476952422551832674251769554429205187188108429792208572320422606306532184662864529469178370302219460359376821126366401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P05AtanP5 * (q11EdgeS004G001082P05AtanDown ^ 2)) = q11EdgeS004G001082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P05AtanDown ^ 2) 5 q11EdgeS004G001082P05AtanP5 q11EdgeS004G001082P05AtanP6 q11EdgeS004G001082P05AtanP5_exact hBridge19
def q11EdgeS004G001082P05AtanSeries : QI := ⟨((-909850550434918233016318234038443275281432190715221855082977435051596113511055162158591454131894972190583178769638923334749993239472778817988974879628384956291 : Rat) / (3465 * 2 ^ 520)), ((-909850550424095605101452389294048558640373432457035239804690988790091693881440082821540520317750103038274159975567335638051212677540762340561809835741695021181 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS004G001082P05AtanShifted : QI := ⟨((439112845814703812599268819048418095570152046463793925498686311912955627988843959799738258374156265162412072182236832448357547035930621709283822694597680527405836845517841901 : Rat) / (330448150634765625 * 2 ^ 520)), ((87822569163147187765649187444986563258704040987411249566351141451328207053979710143848291921782953400650508182089409750497562004640534075895622549938216659308744664483480887 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS004G001082P05AtanPositive : QI := ⟨((268506245890091226541627252983711874540210309996156851324230125112865903010400315280899491888984544314529135294800637855813656694739959699598281634348167096744869485241842377 : Rat) / (66089630126953125 * 2 ^ 520)), ((1342531229451488258942784532323254159214217559603800394485435353252784532080835969619227212481952322079821410637168034535462457641222844991209167123799984696327125577157368339 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G001082P05AtanValue : QI := ⟨((81339813041 : Rat) / 68719476736), ((650718504329 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_6cfb9cb120250ca9 : q11EdgeS004G001082P05AtanSeries.lo = N3.frac (-909850550434918233016318234038443275281432190715221855082977435051596113511055162158591454131894972190583178769638923334749993239472778817988974879628384956291) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd2a3c9f67dad9c2 : q11EdgeS004G001082P05AtanSeries.hi = N3.frac (-909850550424095605101452389294048558640373432457035239804690988790091693881440082821540520317750103038274159975567335638051212677540762340561809835741695021181) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P05AtanSeries_exact : atser q11EdgeS004G001082P05AtanRatio = q11EdgeS004G001082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G001082P05AtanRatio q11EdgeS004G001082P05AtanDown q11EdgeS004G001082P05AtanUp q11EdgeS004G001082P05AtanH0 q11EdgeS004G001082P05AtanP6 q11EdgeS004G001082P05AtanSeries
    q11EdgeS004G001082P05AtanDown_exact q11EdgeS004G001082P05AtanUp_exact q11EdgeS004G001082P05AtanH0_exact q11EdgeS004G001082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P05AtanDown = N3.frac (-84278596207) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G001082P05AtanUp = N3.frac (-42139298103) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G001082P05AtanH0 = N3.frac (8930034071663291894769449571741238691984793870571656044222070626652736399322771116415849050856773734657450626945250286005733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dbfa1dd274b15e91
  have hBridge7 : q11EdgeS004G001082P05AtanP6 = N3.frac (128412564019397476952422551832674251769554429205187188108429792208572320422606306532184662864529469178370302219460359376821126366401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_295421b99153f38f
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-84278596207 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84278596206 rfl
  have hBridge11 : q11EdgeS004G001082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-84278596207 : Int) * (8930034071663291894769449571741238691984793870571656044222070626652736399322771116415849050856773734657450626945250286005733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-752610735640462678463650375816428933611791290002037220010282825781101423010134935180693931252222240973958642852357742750828434394054731 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanH0) = N3.frac (-752610735640462678463650375816428933611791290002037220010282825781101423010134935180693931252222240973958642852357742750828434394054731) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G001082P05AtanDown) = N3.frac (84278596207) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-84278596207) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (84278596207 : Int) * (128412564019397476952422551832674251769554429205187188108429792208572320422606306532184662864529469178370302219460359376821126366401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10822430630896336875507809196346481093852132955292338976440106590355181316853856502757657651118107075935922759074455525362213864300831010841007 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G001082P05AtanDown) * q11EdgeS004G001082P05AtanP6) = N3.frac (10822430630896336875507809196346481093852132955292338976440106590355181316853856502757657651118107075935922759074455525362213864300831010841007) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (10822430630896336875507809196346481093852132955292338976440106590355181316853856502757657651118107075935922759074455525362213864300831010841007 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (832494663915102836577523784334344699527087150407102998187700506950398562834912038673665973162931313533532519928804271181708758792371616218539 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G001082P05AtanDown) * q11EdgeS004G001082P05AtanP6) / (13 : Rat)) = N3.frac (832494663915102836577523784334344699527087150407102998187700506950398562834912038673665973162931313533532519928804271181708758792371616218539) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-752610735640462678463650375816428933611791290002037220010282825781101423010134935180693931252222240973958642852357742750828434394054731 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (832494663915102836577523784334344699527087150407102998187700506950398562834912038673665973162931313533532519928804271181708758792371616218539 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-909850550434918233016318234038443275281432190715221855082977435051596113511055162158591454131894972190583178769638923334749993239472778817988974879628384956291 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanH0) - (((-q11EdgeS004G001082P05AtanDown) * q11EdgeS004G001082P05AtanP6) / (13 : Rat))) = N3.frac (-909850550434918233016318234038443275281432190715221855082977435051596113511055162158591454131894972190583178769638923334749993239472778817988974879628384956291) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-752610735640462678463650375816428933611791290002037220010282825781101423010134935180693931252222240973958642852357742750828434394054731 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (832494663915102836577523784334344699527087150407102998187700506950398562834912038673665973162931313533532519928804271181708758792371616218539 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-909850550434912463828297302375785793041606753706454132369025113827818672746541995896551008191466963685389159655636135954386886625873489576290543744327990481021 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanH0) + (((-q11EdgeS004G001082P05AtanDown) * q11EdgeS004G001082P05AtanP6) / (13 : Rat))) = N3.frac (-909850550434912463828297302375785793041606753706454132369025113827818672746541995896551008191466963685389159655636135954386886625873489576290543744327990481021) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-42139298103 : Int) * 1099511627776 - (-84278596207 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G001082P05AtanUp - q11EdgeS004G001082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-909850550434912463828297302375785793041606753706454132369025113827818672746541995896551008191466963685389159655636135954386886625873489576290543744327990481021 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-909850550424095605101452389294048558640373432457035239804690988790091693881440082821540520317750103038274159975567335638051212677540762340561809835741695021181 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanH0) + (((-q11EdgeS004G001082P05AtanDown) * q11EdgeS004G001082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G001082P05AtanUp - q11EdgeS004G001082P05AtanDown)) = N3.frac (-909850550424095605101452389294048558640373432457035239804690988790091693881440082821540520317750103038274159975567335638051212677540762340561809835741695021181) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G001082P05AtanSeries.lo = N3.frac (-909850550434918233016318234038443275281432190715221855082977435051596113511055162158591454131894972190583178769638923334749993239472778817988974879628384956291) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6cfb9cb120250ca9
  have hBridge53 : q11EdgeS004G001082P05AtanSeries.hi = N3.frac (-909850550424095605101452389294048558640373432457035239804690988790091693881440082821540520317750103038274159975567335638051212677540762340561809835741695021181) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd2a3c9f67dad9c2
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-909850550434918233016318234038443275281432190715221855082977435051596113511055162158591454131894972190583178769638923334749993239472778817988974879628384956291 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-909850550434918233016318234038443275281432190715221855082977435051596113511055162158591454131894972190583178769638923334749993239472778817988974879628384956291 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanH0) - (((-q11EdgeS004G001082P05AtanDown) * q11EdgeS004G001082P05AtanP6) / (13 : Rat))) = q11EdgeS004G001082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-909850550424095605101452389294048558640373432457035239804690988790091693881440082821540520317750103038274159975567335638051212677540762340561809835741695021181 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-909850550424095605101452389294048558640373432457035239804690988790091693881440082821540520317750103038274159975567335638051212677540762340561809835741695021181 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G001082P05AtanDown * q11EdgeS004G001082P05AtanH0) + (((-q11EdgeS004G001082P05AtanDown) * q11EdgeS004G001082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G001082P05AtanUp - q11EdgeS004G001082P05AtanDown)) = q11EdgeS004G001082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1dc90cbabec4b7b2 : q11EdgeS004G001082P05AtanShifted.lo = N3.frac (439112845814703812599268819048418095570152046463793925498686311912955627988843959799738258374156265162412072182236832448357547035930621709283822694597680527405836845517841901) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cb26ebaf78bfccf9 : q11EdgeS004G001082P05AtanShifted.hi = N3.frac (87822569163147187765649187444986563258704040987411249566351141451328207053979710143848291921782953400650508182089409750497562004640534075895622549938216659308744664483480887) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P05AtanShifted_exact : atanS q11EdgeS004G001082P05AtanReduced = q11EdgeS004G001082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G001082P05AtanReduced q11EdgeS004G001082P05AtanRatio q11EdgeS004G001082P05AtanIndex q11EdgeS004G001082P05AtanSeries q11EdgeS004G001082P05AtanShifted
    q11EdgeS004G001082P05AtanIndex_exact q11EdgeS004G001082P05AtanRatio_exact q11EdgeS004G001082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G001082P05AtanSeries.lo = N3.frac (-909850550434918233016318234038443275281432190715221855082977435051596113511055162158591454131894972190583178769638923334749993239472778817988974879628384956291) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6cfb9cb120250ca9
  have hBridge9 : q11EdgeS004G001082P05AtanSeries.hi = N3.frac (-909850550424095605101452389294048558640373432457035239804690988790091693881440082821540520317750103038274159975567335638051212677540762340561809835741695021181) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd2a3c9f67dad9c2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((463647609000806116214 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-909850550434918233016318234038443275281432190715221855082977435051596113511055162158591454131894972190583178769638923334749993239472778817988974879628384956291 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (439112845814703812599268819048418095570152046463793925498686311912955627988843959799738258374156265162412072182236832448357547035930621709283822694597680527405836845517841901 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G001082P05AtanSeries.lo) = N3.frac (439112845814703812599268819048418095570152046463793925498686311912955627988843959799738258374156265162412072182236832448357547035930621709283822694597680527405836845517841901) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt18 : ((463647609000806116215 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-909850550424095605101452389294048558640373432457035239804690988790091693881440082821540520317750103038274159975567335638051212677540762340561809835741695021181 : Int) * 1000000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (87822569163147187765649187444986563258704040987411249566351141451328207053979710143848291921782953400650508182089409750497562004640534075895622549938216659308744664483480887 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G001082P05AtanSeries.hi) = N3.frac (87822569163147187765649187444986563258704040987411249566351141451328207053979710143848291921782953400650508182089409750497562004640534075895622549938216659308744664483480887) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G001082P05AtanShifted.lo = N3.frac (439112845814703812599268819048418095570152046463793925498686311912955627988843959799738258374156265162412072182236832448357547035930621709283822694597680527405836845517841901) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1dc90cbabec4b7b2
  have hBridge21 : q11EdgeS004G001082P05AtanShifted.hi = N3.frac (87822569163147187765649187444986563258704040987411249566351141451328207053979710143848291921782953400650508182089409750497562004640534075895622549938216659308744664483480887) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb26ebaf78bfccf9
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (439112845814703812599268819048418095570152046463793925498686311912955627988843959799738258374156265162412072182236832448357547035930621709283822694597680527405836845517841901 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (439112845814703812599268819048418095570152046463793925498686311912955627988843959799738258374156265162412072182236832448357547035930621709283822694597680527405836845517841901 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G001082P05AtanSeries.lo) = q11EdgeS004G001082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt27 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt28 : (87822569163147187765649187444986563258704040987411249566351141451328207053979710143848291921782953400650508182089409750497562004640534075895622549938216659308744664483480887 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (87822569163147187765649187444986563258704040987411249566351141451328207053979710143848291921782953400650508182089409750497562004640534075895622549938216659308744664483480887 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G001082P05AtanSeries.hi) = q11EdgeS004G001082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G001082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bb1b4ea4c50cef65 : q11EdgeS004G001082P05AtanPositive.lo = N3.frac (268506245890091226541627252983711874540210309996156851324230125112865903010400315280899491888984544314529135294800637855813656694739959699598281634348167096744869485241842377) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_12cdb0337c3e5926 : q11EdgeS004G001082P05AtanPositive.hi = N3.frac (1342531229451488258942784532323254159214217559603800394485435353252784532080835969619227212481952322079821410637168034535462457641222844991209167123799984696327125577157368339) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P05AtanPositive_exact : atanP q11EdgeS004G001082P05AtanMagnitude = q11EdgeS004G001082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G001082P05AtanMagnitude q11EdgeS004G001082P05AtanReduced q11EdgeS004G001082P05AtanShifted q11EdgeS004G001082P05AtanPositive
    q11EdgeS004G001082P05AtanReduced_exact q11EdgeS004G001082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P05AtanMagnitude = N3.frac (3654852868275381366677) (1490167182975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1490167182975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1490167182974999999999 rfl
  have hInt7 : (1 : Int) * 1490167182975000000000 < (3654852868275381366677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2164685685300381366676 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G001082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G001082P05AtanShifted.lo = N3.frac (439112845814703812599268819048418095570152046463793925498686311912955627988843959799738258374156265162412072182236832448357547035930621709283822694597680527405836845517841901) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1dc90cbabec4b7b2
  have hBridge24 : q11EdgeS004G001082P05AtanShifted.hi = N3.frac (87822569163147187765649187444986563258704040987411249566351141451328207053979710143848291921782953400650508182089409750497562004640534075895622549938216659308744664483480887) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb26ebaf78bfccf9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) - (87822569163147187765649187444986563258704040987411249566351141451328207053979710143848291921782953400650508182089409750497562004640534075895622549938216659308744664483480887 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (268506245890091226541627252983711874540210309996156851324230125112865903010400315280899491888984544314529135294800637855813656694739959699598281634348167096744869485241842377 : Int) * 100000000000000000000 * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082P05AtanShifted.hi) = N3.frac (268506245890091226541627252983711874540210309996156851324230125112865903010400315280899491888984544314529135294800637855813656694739959699598281634348167096744869485241842377) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (439112845814703812599268819048418095570152046463793925498686311912955627988843959799738258374156265162412072182236832448357547035930621709283822694597680527405836845517841901 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1342531229451488258942784532323254159214217559603800394485435353252784532080835969619227212481952322079821410637168034535462457641222844991209167123799984696327125577157368339 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082P05AtanShifted.lo) = N3.frac (1342531229451488258942784532323254159214217559603800394485435353252784532080835969619227212481952322079821410637168034535462457641222844991209167123799984696327125577157368339) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G001082P05AtanPositive.lo = N3.frac (268506245890091226541627252983711874540210309996156851324230125112865903010400315280899491888984544314529135294800637855813656694739959699598281634348167096744869485241842377) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb1b4ea4c50cef65
  have hBridge46 : q11EdgeS004G001082P05AtanPositive.hi = N3.frac (1342531229451488258942784532323254159214217559603800394485435353252784532080835969619227212481952322079821410637168034535462457641222844991209167123799984696327125577157368339) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12cdb0337c3e5926
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (268506245890091226541627252983711874540210309996156851324230125112865903010400315280899491888984544314529135294800637855813656694739959699598281634348167096744869485241842377 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (268506245890091226541627252983711874540210309996156851324230125112865903010400315280899491888984544314529135294800637855813656694739959699598281634348167096744869485241842377 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082P05AtanShifted.hi) = q11EdgeS004G001082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1342531229451488258942784532323254159214217559603800394485435353252784532080835969619227212481952322079821410637168034535462457641222844991209167123799984696327125577157368339 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1342531229451488258942784532323254159214217559603800394485435353252784532080835969619227212481952322079821410637168034535462457641222844991209167123799984696327125577157368339 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082P05AtanShifted.lo) = q11EdgeS004G001082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G001082P05AtanValue_exact : atanI q11EdgeS004G001082P05AtanArgument = q11EdgeS004G001082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G001082P05AtanArgument q11EdgeS004G001082P05AtanMagnitude q11EdgeS004G001082P05AtanPositive q11EdgeS004G001082P05AtanValue
    q11EdgeS004G001082P05AtanMagnitude_exact q11EdgeS004G001082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P05AtanArgument = N3.frac (3654852868275381366677) (1490167182975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1490167182975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1490167182974999999999 rfl
  have hInt7 : (0 : Int) * 1490167182975000000000 ≤ (3654852868275381366677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3654852868275381366677 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G001082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082P05AtanPositive.lo = N3.frac (268506245890091226541627252983711874540210309996156851324230125112865903010400315280899491888984544314529135294800637855813656694739959699598281634348167096744869485241842377) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb1b4ea4c50cef65
  have hBridge10 : q11EdgeS004G001082P05AtanPositive.hi = N3.frac (1342531229451488258942784532323254159214217559603800394485435353252784532080835969619227212481952322079821410637168034535462457641222844991209167123799984696327125577157368339) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12cdb0337c3e5926
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1301437008656 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (268506245890091226541627252983711874540210309996156851324230125112865903010400315280899491888984544314529135294800637855813656694739959699598281634348167096744869485241842377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 59194467769136621070156959594300750058248797837304553874262124440419892765451101544503614383296255414661756055502179302095975173169003839348596157236657894929320960487063552 rfl
  have hInt13 : (268506245890091226541627252983711874540210309996156851324230125112865903010400315280899491888984544314529135294800637855813656694739959699598281634348167096744869485241842377 : Int) * 1099511627776 < ((1301437008656 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 167651501358066010521757086395851871190364495953479836036929967368642179325392845108907003014888902675894691154537733618842780705460853899247070804707098905070679039512936447 rfl
  have hBridge14 : (rdn q11EdgeS004G001082P05AtanPositive.lo) = N3.frac (1301437008656) 1099511627776 := root129_rdn_cert (1301437008656 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1301437008658 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1342531229451488258942784532323254159214217559603800394485435353252784532080835969619227212481952322079821410637168034535462457641222844991209167123799984696327125577157368339 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 296577289538100172345302231572711139965131378109129934485423739084291914833796036138360642465342124849758731904421843122300660225082419913115743759013803923461545326295384063 rfl
  have hInt17 : (1342531229451488258942784532323254159214217559603800394485435353252784532080835969619227212481952322079821410637168034535462457641222844991209167123799984696327125577157368339 : Int) * 1099511627776 ≤ (1301437008658 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 837652556097912985614267998378051966277935090844792015070536719961018445620423697128692444525583665603023504145777721482393119168066868779862591050704980076538454673704615936 rfl
  have hBridge18 : (rup q11EdgeS004G001082P05AtanPositive.hi) = N3.frac (1301437008658) 1099511627776 := root129_rup_cert (1301437008658 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G001082P05AtanValue.lo = N3.frac (81339813041) (68719476736) := rfl
  have hBridge20 : q11EdgeS004G001082P05AtanValue.hi = N3.frac (650718504329) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1301437008656 : Int) * 68719476736 = (81339813041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G001082P05AtanPositive.lo) = q11EdgeS004G001082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1301437008658 : Int) * 549755813888 = (650718504329 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G001082P05AtanPositive.hi) = q11EdgeS004G001082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G001082P05 : EV := ⟨⟨((-23766381125 : Rat) / 137438953472), ((-47532762249 : Rat) / 274877906944)⟩, ⟨((107505197425 : Rat) / 274877906944), ((430020789701 : Rat) / 1099511627776)⟩, ⟨((81339813041 : Rat) / 68719476736), ((650718504329 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G001082P05AtU_exact : edge q11EdgeS004G001082P05U q11EdgeS004G001082Y = q11EdgeS004G001082P05 := by
  refine q11Edge082_exact q11EdgeS004G001082P05U q11EdgeS004G001082Y q11EdgeS004G001082P05LogArgument q11EdgeS004G001082P05AtanArgument q11EdgeS004G001082P05LogValue q11EdgeS004G001082P05AtanValue q11EdgeS004G001082P05
    q11EdgeS004G001082P05LogArgument_exact q11EdgeS004G001082P05AtanArgument_exact q11EdgeS004G001082P05LogValue_exact q11EdgeS004G001082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P05U = N3.frac (3654852868275381366677) (2669378786309616302500) := rfl
  have hBridge5 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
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
  have hInt17 : 0 < (2669378786309616302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2669378786309616302499 rfl
  have hInt18 : (0 : Int) * 2669378786309616302500 ≤ (3654852868275381366677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3654852868275381366677 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G001082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1067751514523846521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067751514523846520 rfl
  have hInt22 : (0 : Int) * 1067751514523846521 ≤ (596066873190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 596066873190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G001082P05LogValue.lo = N3.frac (107505197425) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G001082P05LogValue.hi = N3.frac (430020789701) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (107505197425 : Int) * (274877906944 : Int) = (107505197425 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P05LogValue.lo) = N3.frac (107505197425) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (430020789701 : Int) * (1099511627776 : Int) = (430020789701 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P05LogValue.hi) = N3.frac (430020789701) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G001082P05AtanValue.lo = N3.frac (81339813041) (68719476736) := rfl
  have hBridge37 : q11EdgeS004G001082P05AtanValue.hi = N3.frac (650718504329) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((107505197425 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-167372709519 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P05LogValue.lo) - (1 : Rat)) = N3.frac (-167372709519) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2669378786309616302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (733753253621502371170940354560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3654852868275381366677 : Int) * (-167372709519 : Int) * (733753253621502371170940354560000 : Int) = (-611722627456539375983774747298363 : Int) * 2669378786309616302500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P05LogValue.lo) - (1 : Rat))) = N3.frac (-611722627456539375983774747298363) (733753253621502371170940354560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (573244729391798727477297152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (596066873190000000 : Int) * (81339813041 : Int) * (573244729391798727477297152 : Int) = (378781000196937931803046875 : Int) * 1067751514523846521 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS004G001082Y * q11EdgeS004G001082P05AtanValue.lo) = N3.frac (378781000196937931803046875) (573244729391798727477297152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (733753253621502371170940354560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (573244729391798727477297152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (733753253621502371170940354560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-611722627456539375983774747298363 : Int) * 573244729391798727477297152 + (378781000196937931803046875 : Int) * 733753253621502371170940354560000) * (733753253621502371170940354560000 : Int) = (-126882947204458823275874747298363 : Int) * 733753253621502371170940354560000 * 573244729391798727477297152 := rfl
  have hBridge57 : ((q11EdgeS004G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P05AtanValue.lo)) = N3.frac (-126882947204458823275874747298363) (733753253621502371170940354560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((430020789701 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-669490838075 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P05LogValue.hi) - (1 : Rat)) = N3.frac (-669490838075) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2669378786309616302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (117400520579440379387350456729600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3654852868275381366677 : Int) * (-669490838075 : Int) * (117400520579440379387350456729600 : Int) = (-97875620392900106042672944313071 : Int) * 2669378786309616302500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P05LogValue.hi) - (1 : Rat))) = N3.frac (-97875620392900106042672944313071) (117400520579440379387350456729600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4585957835134389819818377216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (596066873190000000 : Int) * (650718504329 : Int) * (4585957835134389819818377216 : Int) = (3030248001580160226871171875 : Int) * 1067751514523846521 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G001082Y * q11EdgeS004G001082P05AtanValue.hi) = N3.frac (3030248001580160226871171875) (4585957835134389819818377216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (117400520579440379387350456729600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4585957835134389819818377216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (117400520579440379387350456729600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-97875620392900106042672944313071 : Int) * 4585957835134389819818377216 + (3030248001580160226871171875 : Int) * 117400520579440379387350456729600) * (117400520579440379387350456729600 : Int) = (-20301271552448004234770944313071 : Int) * 117400520579440379387350456729600 * 4585957835134389819818377216 := rfl
  have hBridge77 : ((q11EdgeS004G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P05AtanValue.hi)) = N3.frac (-20301271552448004234770944313071) (117400520579440379387350456729600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (733753253621502371170940354560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-190131049000 : Int) * 733753253621502371170940354560000 ≤ (-126882947204458823275874747298363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 428505321495687816608972969869312 rfl
  have hInt80 : (-126882947204458823275874747298363 : Int) * 1099511627776 < ((-190131049000 : Int)+1) * 733753253621502371170940354560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305247932125814554561967384690687 rfl
  have hBridge81 : (rdn ((q11EdgeS004G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P05AtanValue.lo))) = N3.frac (-190131049000) 1099511627776 := root129_rdn_cert (-190131049000 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (117400520579440379387350456729600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-190131048996 : Int)-1) * 117400520579440379387350456729600 < (-20301271552448004234770944313071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8177910361056290292560616751103 rfl
  have hInt84 : (-20301271552448004234770944313071 : Int) * 1099511627776 ≤ (-190131048996 : Int) * 117400520579440379387350456729600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109222610218384089094789839978496 rfl
  have hBridge85 : (rup ((q11EdgeS004G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P05AtanValue.hi))) = N3.frac (-190131048996) 1099511627776 := root129_rup_cert (-190131048996 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G001082P05.g.lo = N3.frac (-23766381125) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-190131049000 : Int) * 137438953472 = (-23766381125 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P05AtanValue.lo))) = q11EdgeS004G001082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G001082P05.g.hi = N3.frac (-47532762249) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-190131048996 : Int) * 274877906944 = (-47532762249 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P05AtanValue.hi))) = q11EdgeS004G001082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G001082P05.l.lo = N3.frac (107505197425) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (107505197425 : Int) * 274877906944 = (107505197425 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P05LogValue.lo) = q11EdgeS004G001082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G001082P05.l.hi = N3.frac (430020789701) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (430020789701 : Int) * 1099511627776 = (430020789701 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P05LogValue.hi) = q11EdgeS004G001082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G001082P05.a.lo = N3.frac (81339813041) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (81339813041 : Int) * 68719476736 = (81339813041 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS004G001082P05AtanValue.lo = q11EdgeS004G001082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G001082P05.a.hi = N3.frac (650718504329) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (650718504329 : Int) * 549755813888 = (650718504329 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G001082P05AtanValue.hi = q11EdgeS004G001082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G001082P05_exact : edge (q11EdgeS004G001082X - pinnedEdge 5) q11EdgeS004G001082Y = q11EdgeS004G001082P05 := by
  rw [q11EdgeS004G001082P05U_exact]
  exact q11EdgeS004G001082P05AtU_exact

end Li2Lean.P0.Q11Data
end
