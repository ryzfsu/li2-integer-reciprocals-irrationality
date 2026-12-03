/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G031.Coordinates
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
def q11EdgeS000G031082F04U : Rat := ((34544700162032700691549 : Rat) / 5002919711718401005000)
def q11EdgeS000G031082F04LogArgument : Rat := ((1193412865585854430964904073997103782840019401 : Rat) / 25029205641900528618149519113985010025000000)
def q11EdgeS000G031082F04AtanArgument : Rat := ((34544700162032700691549 : Rat) / 276688093550000000000)
theorem q11EdgeS000G031082F04U_exact : q11EdgeS000G031082X + frequencyEdge 4 = q11EdgeS000G031082F04U := by
  have hBridge1 : q11EdgeS000G031082X = N3.frac (12031561459299896169049) (5002919711718401005000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031561459299896169049 : Int) * 2 + (9 : Int) * 5002919711718401005000) * (5002919711718401005000 : Int) = (34544700162032700691549 : Int) * 5002919711718401005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G031082X + frequencyEdge 4) = N3.frac (34544700162032700691549) (5002919711718401005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G031082F04U = N3.frac (34544700162032700691549) (5002919711718401005000) := rfl
  have hInt9 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34544700162032700691549 : Int) * 5002919711718401005000 = (34544700162032700691549 : Int) * 5002919711718401005000 := rfl
  have hBridge12 : (q11EdgeS000G031082X + frequencyEdge 4) = q11EdgeS000G031082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G031082F04LogArgument_exact : q11EdgeS000G031082F04U ^ 2 + q11EdgeS000G031082Y ^ 2 = q11EdgeS000G031082F04LogArgument := by
  have hBridge1 : q11EdgeS000G031082F04U = N3.frac (34544700162032700691549) (5002919711718401005000) := rfl
  have hInt2 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34544700162032700691549 : Int) * (34544700162032700691549 : Int) * (25029205641900528618149519113985010025000000 : Int) = (1193336309284742097413301573997103782840019401 : Int) * 5002919711718401005000 * 5002919711718401005000 := rfl
  have hBridge6 : (q11EdgeS000G031082F04U * q11EdgeS000G031082F04U) = N3.frac (1193336309284742097413301573997103782840019401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F04U ^ 2) = (q11EdgeS000G031082F04U * q11EdgeS000G031082F04U) := pow_two q11EdgeS000G031082F04U
  have hBridge8 : (q11EdgeS000G031082F04U ^ 2) = N3.frac (1193336309284742097413301573997103782840019401) (25029205641900528618149519113985010025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt10 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001168225676021144725980764559400401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55337618710000000 : Int) * (55337618710000000 : Int) * (1001168225676021144725980764559400401 : Int) = (3062252044493342064100000000000000 : Int) * 1000583942343680201 * 1000583942343680201 := rfl
  have hBridge14 : (q11EdgeS000G031082Y * q11EdgeS000G031082Y) = N3.frac (3062252044493342064100000000000000) (1001168225676021144725980764559400401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G031082Y ^ 2) = (q11EdgeS000G031082Y * q11EdgeS000G031082Y) := pow_two q11EdgeS000G031082Y
  have hBridge16 : (q11EdgeS000G031082Y ^ 2) = N3.frac (3062252044493342064100000000000000) (1001168225676021144725980764559400401) := hBridge15.trans hBridge14
  have hInt17 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001168225676021144725980764559400401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1193336309284742097413301573997103782840019401 : Int) * 1001168225676021144725980764559400401 + (3062252044493342064100000000000000 : Int) * 25029205641900528618149519113985010025000000) * (25029205641900528618149519113985010025000000 : Int) = (1193412865585854430964904073997103782840019401 : Int) * 25029205641900528618149519113985010025000000 * 1001168225676021144725980764559400401 := rfl
  have hBridge21 : ((q11EdgeS000G031082F04U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = N3.frac (1193412865585854430964904073997103782840019401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G031082F04LogArgument = N3.frac (1193412865585854430964904073997103782840019401) (25029205641900528618149519113985010025000000) := rfl
  have hInt23 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1193412865585854430964904073997103782840019401 : Int) * 25029205641900528618149519113985010025000000 = (1193412865585854430964904073997103782840019401 : Int) * 25029205641900528618149519113985010025000000 := rfl
  have hBridge26 : ((q11EdgeS000G031082F04U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = q11EdgeS000G031082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G031082F04AtanArgument_exact : q11EdgeS000G031082F04U / q11EdgeS000G031082Y = q11EdgeS000G031082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G031082F04U = N3.frac (34544700162032700691549) (5002919711718401005000) := rfl
  have hBridge2 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55337618710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34544700162032700691549 : Int) * 1000583942343680201 * (276688093550000000000 : Int) = (34544700162032700691549 : Int) * 5002919711718401005000 * (55337618710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G031082F04U / q11EdgeS000G031082Y) = N3.frac (34544700162032700691549) (276688093550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G031082F04AtanArgument = N3.frac (34544700162032700691549) (276688093550000000000) := rfl
  have hInt10 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34544700162032700691549 : Int) * 276688093550000000000 = (34544700162032700691549 : Int) * 276688093550000000000 := rfl
  have hBridge13 : (q11EdgeS000G031082F04U / q11EdgeS000G031082Y) = q11EdgeS000G031082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G031082F04LogK : Int := 6
def q11EdgeS000G031082F04LogDown : Rat := ((409575062161 : Rat) / 549755813888)
def q11EdgeS000G031082F04LogUp : Rat := ((819150124323 : Rat) / 1099511627776)
def q11EdgeS000G031082F04LogY : Rat := ((-140180751727 : Rat) / 959330876049)
theorem q11EdgeS000G031082F04LogK_exact : logRed q11EdgeS000G031082F04LogArgument = q11EdgeS000G031082F04LogK := by
  have hBridge1 : q11EdgeS000G031082F04LogArgument = N3.frac (1193412865585854430964904073997103782840019401) (25029205641900528618149519113985010025000000) := rfl
  have hInt2 : (25029205641900528618149519113985010025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11209868889731165608958077798811460722659399 : Int) * 1193412865585854430964904073997103782840019401 + (534495658629299051668149685402342735176560139 : Int) * 25029205641900528618149519113985010025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G031082F04LogArgument.num = (1193412865585854430964904073997103782840019401 : Int) ∧ q11EdgeS000G031082F04LogArgument.den = (25029205641900528618149519113985010025000000 : Nat) := N3.canonical hInt2 (-11209868889731165608958077798811460722659399) (534495658629299051668149685402342735176560139) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1193412865585854430964904073997103782840019401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1193412865585854430964904073997103782840019401 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1193412865585854430964904073997103782840019401 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25029205641900528618149519113985010025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25029205641900528618149519113985010025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25029205641900528618149519113985010025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (800934580540816915780784611647520320800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1193412865585854430964904073997103782840019401 : Int) * 1 * (800934580540816915780784611647520320800000000 : Int) = (1193412865585854430964904073997103782840019401 : Int) * 25029205641900528618149519113985010025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G031082F04LogArgument / pow2z (5 : Int)) = N3.frac (1193412865585854430964904073997103782840019401) (800934580540816915780784611647520320800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (800934580540816915780784611647520320800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800934580540816915780784611647520320799999999 rfl
  have hInt41 : (4 : Int) * 800934580540816915780784611647520320800000000 < (1193412865585854430964904073997103782840019401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376500274594295629771573775401230065320058202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G031082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G031082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G031082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1193412865585854430964904073997103782840019401 : Int) - (Nat.log2 25029205641900528618149519113985010025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G031082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G031082F04LogDown_exact : rdn (q11EdgeS000G031082F04LogArgument / pow2z q11EdgeS000G031082F04LogK) = q11EdgeS000G031082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G031082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G031082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F04LogArgument = N3.frac (1193412865585854430964904073997103782840019401) (25029205641900528618149519113985010025000000) := rfl
  have hInt10 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1601869161081633831561569223295040641600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1193412865585854430964904073997103782840019401 : Int) * 1 * (1601869161081633831561569223295040641600000000 : Int) = (1193412865585854430964904073997103782840019401 : Int) * 25029205641900528618149519113985010025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F04LogArgument / pow2z q11EdgeS000G031082F04LogK) = N3.frac (1193412865585854430964904073997103782840019401) (1601869161081633831561569223295040641600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1601869161081633831561569223295040641600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819150124322 : Int) * 1601869161081633831561569223295040641600000000 ≤ (1193412865585854430964904073997103782840019401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1525300155463260068708014927354302793730482176 rfl
  have hInt18 : (1193412865585854430964904073997103782840019401 : Int) * 1099511627776 < ((819150124322 : Int)+1) * 1601869161081633831561569223295040641600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76569005618373762853554295940737847869517823 rfl
  have hBridge19 : (rdn (q11EdgeS000G031082F04LogArgument / pow2z q11EdgeS000G031082F04LogK)) = N3.frac (819150124322) 1099511627776 := root129_rdn_cert (819150124322 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082F04LogDown = N3.frac (409575062161) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819150124322 : Int) * 549755813888 = (409575062161 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G031082F04LogArgument / pow2z q11EdgeS000G031082F04LogK)) = q11EdgeS000G031082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082F04LogUp_exact : rup (q11EdgeS000G031082F04LogArgument / pow2z q11EdgeS000G031082F04LogK) = q11EdgeS000G031082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G031082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G031082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F04LogArgument = N3.frac (1193412865585854430964904073997103782840019401) (25029205641900528618149519113985010025000000) := rfl
  have hInt10 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1601869161081633831561569223295040641600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1193412865585854430964904073997103782840019401 : Int) * 1 * (1601869161081633831561569223295040641600000000 : Int) = (1193412865585854430964904073997103782840019401 : Int) * 25029205641900528618149519113985010025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F04LogArgument / pow2z q11EdgeS000G031082F04LogK) = N3.frac (1193412865585854430964904073997103782840019401) (1601869161081633831561569223295040641600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1601869161081633831561569223295040641600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819150124323 : Int)-1) * 1601869161081633831561569223295040641600000000 < (1193412865585854430964904073997103782840019401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1525300155463260068708014927354302793730482175 rfl
  have hInt18 : (1193412865585854430964904073997103782840019401 : Int) * 1099511627776 ≤ (819150124323 : Int) * 1601869161081633831561569223295040641600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76569005618373762853554295940737847869517824 rfl
  have hBridge19 : (rup (q11EdgeS000G031082F04LogArgument / pow2z q11EdgeS000G031082F04LogK)) = N3.frac (819150124323) 1099511627776 := root129_rup_cert (819150124323 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082F04LogUp = N3.frac (819150124323) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819150124323 : Int) * 1099511627776 = (819150124323 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G031082F04LogArgument / pow2z q11EdgeS000G031082F04LogK)) = q11EdgeS000G031082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082F04LogY_exact : logCoordinate q11EdgeS000G031082F04LogDown = q11EdgeS000G031082F04LogY := by
  have hBridge1 : q11EdgeS000G031082F04LogDown = N3.frac (409575062161) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409575062161 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140180751727 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G031082F04LogDown - (1 : Rat)) = N3.frac (-140180751727) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409575062161 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (959330876049 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G031082F04LogDown + (1 : Rat)) = N3.frac (959330876049) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140180751727 : Int) * 549755813888 * (959330876049 : Int) = (-140180751727 : Int) * 549755813888 * (959330876049 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G031082F04LogDown - (1 : Rat)) / (q11EdgeS000G031082F04LogDown + (1 : Rat))) = N3.frac (-140180751727) (959330876049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G031082F04LogDown = ((q11EdgeS000G031082F04LogDown - (1 : Rat)) / (q11EdgeS000G031082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G031082F04LogDown = N3.frac (-140180751727) (959330876049) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G031082F04LogY = N3.frac (-140180751727) (959330876049) := rfl
  have hInt23 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140180751727 : Int) * 959330876049 = (-140180751727 : Int) * 959330876049 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G031082F04LogDown = q11EdgeS000G031082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G031082F04LogH0 : Rat := ((36573533602834657914391311219285696410573748386298914449665067449423303858734283132810148663630195690333719091221107736596 : Rat) / 36311727788711918318230465936340743011601089294864215951043658932956046453930822663998703049558141373741311132859796860055)
def q11EdgeS000G031082F04LogH1 : Rat := ((13323015031164398748087672125765560414766432269778900574191676133095612032370410967782535306340829 : Rat) / 39455728740975934761592130910297076983137266267123962943077514617623629770418584873937091939888055)
def q11EdgeS000G031082F04LogH2 : Rat := ((8707371534440331653634683326219343063089796029582798005381131527028939936 : Rat) / 42871948686655898557247603806775612575267165033796215730169866797551716055)
def q11EdgeS000G031082F04LogH3 : Rat := ((1353459996824875743369271619128848701973882812305 : Rat) / 9316791466494624536402499886683745886223422468811)
def q11EdgeS000G031082F04LogH4 : Rat := ((1144480979504786793521908 : Rat) / 10123473027150359820354411)
def q11EdgeS000G031082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082F04LogP1 : Rat := ((19650643154746813482529 : Rat) / 920315729740941801850401)
def q11EdgeS000G031082F04LogP2 : Rat := ((386147776395197798212104515290619092988235841 : Rat) / 846981042408602230582045444243976898747583860801)
def q11EdgeS000G031082F04LogP3 : Rat := ((7588052158940996777573092282802667182917278806843046207645185121889 : Rat) / 779489976121016337404501887395920228641221182432658467821270305410031201)
def q11EdgeS000G031082F04LogP4 : Rat := ((149110105214955677875583169429756391663497244949363789156235020731149100563162821436977281 : Rat) / 717376886199562450210766016550855945147950295765890235328682083956793268553065179526128944361601)
def q11EdgeS000G031082F04LogP5 : Rat := ((2930109468345845926815104326041110704868660630060389901026500474188298309840993013277383711144390653318663423649 : Rat) / 660213232522034878513281198842558963847292532633894835473521071508291753707833139345430964537420752249842020597450852001)
def q11EdgeS000G031082F04LogP6 : Rat := ((57578535566809122222354572733910793722392675828371713775864374241251220340232913120193727990919874162331541358126972091552923786928321 : Rat) / 607604622873142619892731110915201365651023270745837019136459335206760847374634179804502010666412116904559251061335890241943658177698195793502401)
theorem q11EdgeS000G031082F04LogH6_exact : hsum (q11EdgeS000G031082F04LogY ^ 2) 6 0 = q11EdgeS000G031082F04LogH6 := by
  have hBridge1 : q11EdgeS000G031082F04LogY = N3.frac (-140180751727) (959330876049) := rfl
  have hInt2 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140180751727 : Int) * (-140180751727 : Int) * (920315729740941801850401 : Int) = (19650643154746813482529 : Int) * 959330876049 * 959330876049 := rfl
  have hBridge6 : (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) = N3.frac (19650643154746813482529) (920315729740941801850401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F04LogY ^ 2) = (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) := pow_two q11EdgeS000G031082F04LogY
  have hBridge8 : (q11EdgeS000G031082F04LogY ^ 2) = N3.frac (19650643154746813482529) (920315729740941801850401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G031082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G031082F04LogH5_exact : hsum (q11EdgeS000G031082F04LogY ^ 2) 5 1 = q11EdgeS000G031082F04LogH5 := by
  have hBridge1 : q11EdgeS000G031082F04LogY = N3.frac (-140180751727) (959330876049) := rfl
  have hInt2 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140180751727 : Int) * (-140180751727 : Int) * (920315729740941801850401 : Int) = (19650643154746813482529 : Int) * 959330876049 * 959330876049 := rfl
  have hBridge6 : (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) = N3.frac (19650643154746813482529) (920315729740941801850401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F04LogY ^ 2) = (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) := pow_two q11EdgeS000G031082F04LogY
  have hBridge8 : (q11EdgeS000G031082F04LogY ^ 2) = N3.frac (19650643154746813482529) (920315729740941801850401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19650643154746813482529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 920315729740941801850401 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G031082F04LogY ^ 2) * q11EdgeS000G031082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082F04LogY ^ 2) * q11EdgeS000G031082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082F04LogY ^ 2) * q11EdgeS000G031082F04LogH6)) = q11EdgeS000G031082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F04LogY ^ 2) 5 0 q11EdgeS000G031082F04LogH6 q11EdgeS000G031082F04LogH5 q11EdgeS000G031082F04LogH6_exact hBridge32
theorem q11EdgeS000G031082F04LogH4_exact : hsum (q11EdgeS000G031082F04LogY ^ 2) 4 2 = q11EdgeS000G031082F04LogH4 := by
  have hBridge1 : q11EdgeS000G031082F04LogY = N3.frac (-140180751727) (959330876049) := rfl
  have hInt2 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140180751727 : Int) * (-140180751727 : Int) * (920315729740941801850401 : Int) = (19650643154746813482529 : Int) * 959330876049 * 959330876049 := rfl
  have hBridge6 : (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) = N3.frac (19650643154746813482529) (920315729740941801850401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F04LogY ^ 2) = (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) := pow_two q11EdgeS000G031082F04LogY
  have hBridge8 : (q11EdgeS000G031082F04LogY ^ 2) = N3.frac (19650643154746813482529) (920315729740941801850401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F04LogH4 = N3.frac (1144480979504786793521908) (10123473027150359820354411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10123473027150359820354411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19650643154746813482529 : Int) * (1 : Int) * (10123473027150359820354411 : Int) = (19650643154746813482529 : Int) * 920315729740941801850401 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G031082F04LogY ^ 2) * q11EdgeS000G031082F04LogH5) = N3.frac (19650643154746813482529) (10123473027150359820354411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10123473027150359820354411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10123473027150359820354411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10123473027150359820354411 + (19650643154746813482529 : Int) * 9) * (10123473027150359820354411 : Int) = (1144480979504786793521908 : Int) * 9 * 10123473027150359820354411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082F04LogY ^ 2) * q11EdgeS000G031082F04LogH5)) = N3.frac (1144480979504786793521908) (10123473027150359820354411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10123473027150359820354411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10123473027150359820354411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1144480979504786793521908 : Int) * 10123473027150359820354411 = (1144480979504786793521908 : Int) * 10123473027150359820354411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082F04LogY ^ 2) * q11EdgeS000G031082F04LogH5)) = q11EdgeS000G031082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F04LogY ^ 2) 4 1 q11EdgeS000G031082F04LogH5 q11EdgeS000G031082F04LogH4 q11EdgeS000G031082F04LogH5_exact hBridge32
theorem q11EdgeS000G031082F04LogH3_exact : hsum (q11EdgeS000G031082F04LogY ^ 2) 3 3 = q11EdgeS000G031082F04LogH3 := by
  have hBridge1 : q11EdgeS000G031082F04LogY = N3.frac (-140180751727) (959330876049) := rfl
  have hInt2 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140180751727 : Int) * (-140180751727 : Int) * (920315729740941801850401 : Int) = (19650643154746813482529 : Int) * 959330876049 * 959330876049 := rfl
  have hBridge6 : (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) = N3.frac (19650643154746813482529) (920315729740941801850401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F04LogY ^ 2) = (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) := pow_two q11EdgeS000G031082F04LogY
  have hBridge8 : (q11EdgeS000G031082F04LogY ^ 2) = N3.frac (19650643154746813482529) (920315729740941801850401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F04LogH3 = N3.frac (1353459996824875743369271619128848701973882812305) (9316791466494624536402499886683745886223422468811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F04LogH4 = N3.frac (1144480979504786793521908) (10123473027150359820354411) := rfl
  have hInt19 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10123473027150359820354411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9316791466494624536402499886683745886223422468811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19650643154746813482529 : Int) * (1144480979504786793521908 : Int) * (9316791466494624536402499886683745886223422468811 : Int) = (22489787325643666740343063888313575370536745332 : Int) * 920315729740941801850401 * 10123473027150359820354411 := rfl
  have hBridge23 : ((q11EdgeS000G031082F04LogY ^ 2) * q11EdgeS000G031082F04LogH4) = N3.frac (22489787325643666740343063888313575370536745332) (9316791466494624536402499886683745886223422468811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9316791466494624536402499886683745886223422468811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9316791466494624536402499886683745886223422468811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9316791466494624536402499886683745886223422468811 + (22489787325643666740343063888313575370536745332 : Int) * 7) * (9316791466494624536402499886683745886223422468811 : Int) = (1353459996824875743369271619128848701973882812305 : Int) * 7 * 9316791466494624536402499886683745886223422468811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082F04LogY ^ 2) * q11EdgeS000G031082F04LogH4)) = N3.frac (1353459996824875743369271619128848701973882812305) (9316791466494624536402499886683745886223422468811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9316791466494624536402499886683745886223422468811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9316791466494624536402499886683745886223422468811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1353459996824875743369271619128848701973882812305 : Int) * 9316791466494624536402499886683745886223422468811 = (1353459996824875743369271619128848701973882812305 : Int) * 9316791466494624536402499886683745886223422468811 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082F04LogY ^ 2) * q11EdgeS000G031082F04LogH4)) = q11EdgeS000G031082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F04LogY ^ 2) 3 2 q11EdgeS000G031082F04LogH4 q11EdgeS000G031082F04LogH3 q11EdgeS000G031082F04LogH4_exact hBridge32
theorem q11EdgeS000G031082F04LogH2_exact : hsum (q11EdgeS000G031082F04LogY ^ 2) 2 4 = q11EdgeS000G031082F04LogH2 := by
  have hBridge1 : q11EdgeS000G031082F04LogY = N3.frac (-140180751727) (959330876049) := rfl
  have hInt2 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140180751727 : Int) * (-140180751727 : Int) * (920315729740941801850401 : Int) = (19650643154746813482529 : Int) * 959330876049 * 959330876049 := rfl
  have hBridge6 : (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) = N3.frac (19650643154746813482529) (920315729740941801850401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F04LogY ^ 2) = (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) := pow_two q11EdgeS000G031082F04LogY
  have hBridge8 : (q11EdgeS000G031082F04LogY ^ 2) = N3.frac (19650643154746813482529) (920315729740941801850401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F04LogH2 = N3.frac (8707371534440331653634683326219343063089796029582798005381131527028939936) (42871948686655898557247603806775612575267165033796215730169866797551716055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F04LogH3 = N3.frac (1353459996824875743369271619128848701973882812305) (9316791466494624536402499886683745886223422468811) := rfl
  have hInt19 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9316791466494624536402499886683745886223422468811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8574389737331179711449520761355122515053433006759243146033973359510343211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19650643154746813482529 : Int) * (1353459996824875743369271619128848701973882812305 : Int) * (8574389737331179711449520761355122515053433006759243146033973359510343211 : Int) = (26596359421830388437032512972844109607272604564710971869431633503719345 : Int) * 920315729740941801850401 * 9316791466494624536402499886683745886223422468811 := rfl
  have hBridge23 : ((q11EdgeS000G031082F04LogY ^ 2) * q11EdgeS000G031082F04LogH3) = N3.frac (26596359421830388437032512972844109607272604564710971869431633503719345) (8574389737331179711449520761355122515053433006759243146033973359510343211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8574389737331179711449520761355122515053433006759243146033973359510343211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42871948686655898557247603806775612575267165033796215730169866797551716055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8574389737331179711449520761355122515053433006759243146033973359510343211 + (26596359421830388437032512972844109607272604564710971869431633503719345 : Int) * 5) * (42871948686655898557247603806775612575267165033796215730169866797551716055 : Int) = (8707371534440331653634683326219343063089796029582798005381131527028939936 : Int) * 5 * 8574389737331179711449520761355122515053433006759243146033973359510343211 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082F04LogY ^ 2) * q11EdgeS000G031082F04LogH3)) = N3.frac (8707371534440331653634683326219343063089796029582798005381131527028939936) (42871948686655898557247603806775612575267165033796215730169866797551716055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42871948686655898557247603806775612575267165033796215730169866797551716055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42871948686655898557247603806775612575267165033796215730169866797551716055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8707371534440331653634683326219343063089796029582798005381131527028939936 : Int) * 42871948686655898557247603806775612575267165033796215730169866797551716055 = (8707371534440331653634683326219343063089796029582798005381131527028939936 : Int) * 42871948686655898557247603806775612575267165033796215730169866797551716055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082F04LogY ^ 2) * q11EdgeS000G031082F04LogH3)) = q11EdgeS000G031082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F04LogY ^ 2) 2 3 q11EdgeS000G031082F04LogH3 q11EdgeS000G031082F04LogH2 q11EdgeS000G031082F04LogH3_exact hBridge32
theorem q11EdgeS000G031082F04LogH1_exact : hsum (q11EdgeS000G031082F04LogY ^ 2) 1 5 = q11EdgeS000G031082F04LogH1 := by
  have hBridge1 : q11EdgeS000G031082F04LogY = N3.frac (-140180751727) (959330876049) := rfl
  have hInt2 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140180751727 : Int) * (-140180751727 : Int) * (920315729740941801850401 : Int) = (19650643154746813482529 : Int) * 959330876049 * 959330876049 := rfl
  have hBridge6 : (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) = N3.frac (19650643154746813482529) (920315729740941801850401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F04LogY ^ 2) = (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) := pow_two q11EdgeS000G031082F04LogY
  have hBridge8 : (q11EdgeS000G031082F04LogY ^ 2) = N3.frac (19650643154746813482529) (920315729740941801850401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F04LogH1 = N3.frac (13323015031164398748087672125765560414766432269778900574191676133095612032370410967782535306340829) (39455728740975934761592130910297076983137266267123962943077514617623629770418584873937091939888055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F04LogH2 = N3.frac (8707371534440331653634683326219343063089796029582798005381131527028939936) (42871948686655898557247603806775612575267165033796215730169866797551716055) := rfl
  have hInt19 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42871948686655898557247603806775612575267165033796215730169866797551716055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39455728740975934761592130910297076983137266267123962943077514617623629770418584873937091939888055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19650643154746813482529 : Int) * (8707371534440331653634683326219343063089796029582798005381131527028939936 : Int) * (39455728740975934761592130910297076983137266267123962943077514617623629770418584873937091939888055 : Int) = (171105450839087160890295155666534753720676847404246259832504593887735442230882676470171326378144 : Int) * 920315729740941801850401 * 42871948686655898557247603806775612575267165033796215730169866797551716055 := rfl
  have hBridge23 : ((q11EdgeS000G031082F04LogY ^ 2) * q11EdgeS000G031082F04LogH2) = N3.frac (171105450839087160890295155666534753720676847404246259832504593887735442230882676470171326378144) (39455728740975934761592130910297076983137266267123962943077514617623629770418584873937091939888055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39455728740975934761592130910297076983137266267123962943077514617623629770418584873937091939888055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39455728740975934761592130910297076983137266267123962943077514617623629770418584873937091939888055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39455728740975934761592130910297076983137266267123962943077514617623629770418584873937091939888055 + (171105450839087160890295155666534753720676847404246259832504593887735442230882676470171326378144 : Int) * 3) * (39455728740975934761592130910297076983137266267123962943077514617623629770418584873937091939888055 : Int) = (13323015031164398748087672125765560414766432269778900574191676133095612032370410967782535306340829 : Int) * 3 * 39455728740975934761592130910297076983137266267123962943077514617623629770418584873937091939888055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082F04LogY ^ 2) * q11EdgeS000G031082F04LogH2)) = N3.frac (13323015031164398748087672125765560414766432269778900574191676133095612032370410967782535306340829) (39455728740975934761592130910297076983137266267123962943077514617623629770418584873937091939888055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39455728740975934761592130910297076983137266267123962943077514617623629770418584873937091939888055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39455728740975934761592130910297076983137266267123962943077514617623629770418584873937091939888055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13323015031164398748087672125765560414766432269778900574191676133095612032370410967782535306340829 : Int) * 39455728740975934761592130910297076983137266267123962943077514617623629770418584873937091939888055 = (13323015031164398748087672125765560414766432269778900574191676133095612032370410967782535306340829 : Int) * 39455728740975934761592130910297076983137266267123962943077514617623629770418584873937091939888055 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082F04LogY ^ 2) * q11EdgeS000G031082F04LogH2)) = q11EdgeS000G031082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F04LogY ^ 2) 1 4 q11EdgeS000G031082F04LogH2 q11EdgeS000G031082F04LogH1 q11EdgeS000G031082F04LogH2_exact hBridge32
theorem q11EdgeS000G031082F04LogH0_exact : hsum (q11EdgeS000G031082F04LogY ^ 2) 0 6 = q11EdgeS000G031082F04LogH0 := by
  have hBridge1 : q11EdgeS000G031082F04LogY = N3.frac (-140180751727) (959330876049) := rfl
  have hInt2 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140180751727 : Int) * (-140180751727 : Int) * (920315729740941801850401 : Int) = (19650643154746813482529 : Int) * 959330876049 * 959330876049 := rfl
  have hBridge6 : (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) = N3.frac (19650643154746813482529) (920315729740941801850401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F04LogY ^ 2) = (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) := pow_two q11EdgeS000G031082F04LogY
  have hBridge8 : (q11EdgeS000G031082F04LogY ^ 2) = N3.frac (19650643154746813482529) (920315729740941801850401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F04LogH0 = N3.frac (36573533602834657914391311219285696410573748386298914449665067449423303858734283132810148663630195690333719091221107736596) (36311727788711918318230465936340743011601089294864215951043658932956046453930822663998703049558141373741311132859796860055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F04LogH1 = N3.frac (13323015031164398748087672125765560414766432269778900574191676133095612032370410967782535306340829) (39455728740975934761592130910297076983137266267123962943077514617623629770418584873937091939888055) := rfl
  have hInt19 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39455728740975934761592130910297076983137266267123962943077514617623629770418584873937091939888055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36311727788711918318230465936340743011601089294864215951043658932956046453930822663998703049558141373741311132859796860055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19650643154746813482529 : Int) * (13323015031164398748087672125765560414766432269778900574191676133095612032370410967782535306340829 : Int) * (36311727788711918318230465936340743011601089294864215951043658932956046453930822663998703049558141373741311132859796860055 : Int) = (261805814122739596160845282944953398972659091434698498621408516467257404803460468811445614072054316592407958361310876541 : Int) * 920315729740941801850401 * 39455728740975934761592130910297076983137266267123962943077514617623629770418584873937091939888055 := rfl
  have hBridge23 : ((q11EdgeS000G031082F04LogY ^ 2) * q11EdgeS000G031082F04LogH1) = N3.frac (261805814122739596160845282944953398972659091434698498621408516467257404803460468811445614072054316592407958361310876541) (36311727788711918318230465936340743011601089294864215951043658932956046453930822663998703049558141373741311132859796860055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36311727788711918318230465936340743011601089294864215951043658932956046453930822663998703049558141373741311132859796860055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36311727788711918318230465936340743011601089294864215951043658932956046453930822663998703049558141373741311132859796860055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36311727788711918318230465936340743011601089294864215951043658932956046453930822663998703049558141373741311132859796860055 + (261805814122739596160845282944953398972659091434698498621408516467257404803460468811445614072054316592407958361310876541 : Int) * 1) * (36311727788711918318230465936340743011601089294864215951043658932956046453930822663998703049558141373741311132859796860055 : Int) = (36573533602834657914391311219285696410573748386298914449665067449423303858734283132810148663630195690333719091221107736596 : Int) * 1 * 36311727788711918318230465936340743011601089294864215951043658932956046453930822663998703049558141373741311132859796860055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082F04LogY ^ 2) * q11EdgeS000G031082F04LogH1)) = N3.frac (36573533602834657914391311219285696410573748386298914449665067449423303858734283132810148663630195690333719091221107736596) (36311727788711918318230465936340743011601089294864215951043658932956046453930822663998703049558141373741311132859796860055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36311727788711918318230465936340743011601089294864215951043658932956046453930822663998703049558141373741311132859796860055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36311727788711918318230465936340743011601089294864215951043658932956046453930822663998703049558141373741311132859796860055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36573533602834657914391311219285696410573748386298914449665067449423303858734283132810148663630195690333719091221107736596 : Int) * 36311727788711918318230465936340743011601089294864215951043658932956046453930822663998703049558141373741311132859796860055 = (36573533602834657914391311219285696410573748386298914449665067449423303858734283132810148663630195690333719091221107736596 : Int) * 36311727788711918318230465936340743011601089294864215951043658932956046453930822663998703049558141373741311132859796860055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082F04LogY ^ 2) * q11EdgeS000G031082F04LogH1)) = q11EdgeS000G031082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F04LogY ^ 2) 0 5 q11EdgeS000G031082F04LogH1 q11EdgeS000G031082F04LogH0 q11EdgeS000G031082F04LogH1_exact hBridge32
theorem q11EdgeS000G031082F04LogP0_exact : (q11EdgeS000G031082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G031082F04LogP0 := by
  have hBridge1 : q11EdgeS000G031082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G031082F04LogP1_exact : (q11EdgeS000G031082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G031082F04LogP1 := by
  have hBridge1 : q11EdgeS000G031082F04LogP1 = N3.frac (19650643154746813482529) (920315729740941801850401) := rfl
  have hBridge2 : q11EdgeS000G031082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082F04LogY = N3.frac (-140180751727) (959330876049) := rfl
  have hInt4 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140180751727 : Int) * (-140180751727 : Int) * (920315729740941801850401 : Int) = (19650643154746813482529 : Int) * 959330876049 * 959330876049 := rfl
  have hBridge8 : (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) = N3.frac (19650643154746813482529) (920315729740941801850401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F04LogY ^ 2) = (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) := pow_two q11EdgeS000G031082F04LogY
  have hBridge10 : (q11EdgeS000G031082F04LogY ^ 2) = N3.frac (19650643154746813482529) (920315729740941801850401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19650643154746813482529 : Int) * (920315729740941801850401 : Int) = (19650643154746813482529 : Int) * 1 * 920315729740941801850401 := rfl
  have hBridge15 : (q11EdgeS000G031082F04LogP0 * (q11EdgeS000G031082F04LogY ^ 2)) = N3.frac (19650643154746813482529) (920315729740941801850401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19650643154746813482529 : Int) * 920315729740941801850401 = (19650643154746813482529 : Int) * 920315729740941801850401 := rfl
  have hBridge19 : (q11EdgeS000G031082F04LogP0 * (q11EdgeS000G031082F04LogY ^ 2)) = q11EdgeS000G031082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F04LogY ^ 2) 0 q11EdgeS000G031082F04LogP0 q11EdgeS000G031082F04LogP1 q11EdgeS000G031082F04LogP0_exact hBridge19
theorem q11EdgeS000G031082F04LogP2_exact : (q11EdgeS000G031082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G031082F04LogP2 := by
  have hBridge1 : q11EdgeS000G031082F04LogP2 = N3.frac (386147776395197798212104515290619092988235841) (846981042408602230582045444243976898747583860801) := rfl
  have hBridge2 : q11EdgeS000G031082F04LogP1 = N3.frac (19650643154746813482529) (920315729740941801850401) := rfl
  have hBridge3 : q11EdgeS000G031082F04LogY = N3.frac (-140180751727) (959330876049) := rfl
  have hInt4 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140180751727 : Int) * (-140180751727 : Int) * (920315729740941801850401 : Int) = (19650643154746813482529 : Int) * 959330876049 * 959330876049 := rfl
  have hBridge8 : (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) = N3.frac (19650643154746813482529) (920315729740941801850401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F04LogY ^ 2) = (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) := pow_two q11EdgeS000G031082F04LogY
  have hBridge10 : (q11EdgeS000G031082F04LogY ^ 2) = N3.frac (19650643154746813482529) (920315729740941801850401) := hBridge9.trans hBridge8
  have hInt11 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (846981042408602230582045444243976898747583860801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19650643154746813482529 : Int) * (19650643154746813482529 : Int) * (846981042408602230582045444243976898747583860801 : Int) = (386147776395197798212104515290619092988235841 : Int) * 920315729740941801850401 * 920315729740941801850401 := rfl
  have hBridge15 : (q11EdgeS000G031082F04LogP1 * (q11EdgeS000G031082F04LogY ^ 2)) = N3.frac (386147776395197798212104515290619092988235841) (846981042408602230582045444243976898747583860801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (846981042408602230582045444243976898747583860801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (846981042408602230582045444243976898747583860801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (386147776395197798212104515290619092988235841 : Int) * 846981042408602230582045444243976898747583860801 = (386147776395197798212104515290619092988235841 : Int) * 846981042408602230582045444243976898747583860801 := rfl
  have hBridge19 : (q11EdgeS000G031082F04LogP1 * (q11EdgeS000G031082F04LogY ^ 2)) = q11EdgeS000G031082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F04LogY ^ 2) 1 q11EdgeS000G031082F04LogP1 q11EdgeS000G031082F04LogP2 q11EdgeS000G031082F04LogP1_exact hBridge19
theorem q11EdgeS000G031082F04LogP3_exact : (q11EdgeS000G031082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G031082F04LogP3 := by
  have hBridge1 : q11EdgeS000G031082F04LogP3 = N3.frac (7588052158940996777573092282802667182917278806843046207645185121889) (779489976121016337404501887395920228641221182432658467821270305410031201) := rfl
  have hBridge2 : q11EdgeS000G031082F04LogP2 = N3.frac (386147776395197798212104515290619092988235841) (846981042408602230582045444243976898747583860801) := rfl
  have hBridge3 : q11EdgeS000G031082F04LogY = N3.frac (-140180751727) (959330876049) := rfl
  have hInt4 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140180751727 : Int) * (-140180751727 : Int) * (920315729740941801850401 : Int) = (19650643154746813482529 : Int) * 959330876049 * 959330876049 := rfl
  have hBridge8 : (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) = N3.frac (19650643154746813482529) (920315729740941801850401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F04LogY ^ 2) = (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) := pow_two q11EdgeS000G031082F04LogY
  have hBridge10 : (q11EdgeS000G031082F04LogY ^ 2) = N3.frac (19650643154746813482529) (920315729740941801850401) := hBridge9.trans hBridge8
  have hInt11 : (846981042408602230582045444243976898747583860801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (779489976121016337404501887395920228641221182432658467821270305410031201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (386147776395197798212104515290619092988235841 : Int) * (19650643154746813482529 : Int) * (779489976121016337404501887395920228641221182432658467821270305410031201 : Int) = (7588052158940996777573092282802667182917278806843046207645185121889 : Int) * 846981042408602230582045444243976898747583860801 * 920315729740941801850401 := rfl
  have hBridge15 : (q11EdgeS000G031082F04LogP2 * (q11EdgeS000G031082F04LogY ^ 2)) = N3.frac (7588052158940996777573092282802667182917278806843046207645185121889) (779489976121016337404501887395920228641221182432658467821270305410031201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (779489976121016337404501887395920228641221182432658467821270305410031201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (779489976121016337404501887395920228641221182432658467821270305410031201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7588052158940996777573092282802667182917278806843046207645185121889 : Int) * 779489976121016337404501887395920228641221182432658467821270305410031201 = (7588052158940996777573092282802667182917278806843046207645185121889 : Int) * 779489976121016337404501887395920228641221182432658467821270305410031201 := rfl
  have hBridge19 : (q11EdgeS000G031082F04LogP2 * (q11EdgeS000G031082F04LogY ^ 2)) = q11EdgeS000G031082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F04LogY ^ 2) 2 q11EdgeS000G031082F04LogP2 q11EdgeS000G031082F04LogP3 q11EdgeS000G031082F04LogP2_exact hBridge19
theorem q11EdgeS000G031082F04LogP4_exact : (q11EdgeS000G031082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G031082F04LogP4 := by
  have hBridge1 : q11EdgeS000G031082F04LogP4 = N3.frac (149110105214955677875583169429756391663497244949363789156235020731149100563162821436977281) (717376886199562450210766016550855945147950295765890235328682083956793268553065179526128944361601) := rfl
  have hBridge2 : q11EdgeS000G031082F04LogP3 = N3.frac (7588052158940996777573092282802667182917278806843046207645185121889) (779489976121016337404501887395920228641221182432658467821270305410031201) := rfl
  have hBridge3 : q11EdgeS000G031082F04LogY = N3.frac (-140180751727) (959330876049) := rfl
  have hInt4 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140180751727 : Int) * (-140180751727 : Int) * (920315729740941801850401 : Int) = (19650643154746813482529 : Int) * 959330876049 * 959330876049 := rfl
  have hBridge8 : (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) = N3.frac (19650643154746813482529) (920315729740941801850401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F04LogY ^ 2) = (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) := pow_two q11EdgeS000G031082F04LogY
  have hBridge10 : (q11EdgeS000G031082F04LogY ^ 2) = N3.frac (19650643154746813482529) (920315729740941801850401) := hBridge9.trans hBridge8
  have hInt11 : (779489976121016337404501887395920228641221182432658467821270305410031201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (717376886199562450210766016550855945147950295765890235328682083956793268553065179526128944361601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7588052158940996777573092282802667182917278806843046207645185121889 : Int) * (19650643154746813482529 : Int) * (717376886199562450210766016550855945147950295765890235328682083956793268553065179526128944361601 : Int) = (149110105214955677875583169429756391663497244949363789156235020731149100563162821436977281 : Int) * 779489976121016337404501887395920228641221182432658467821270305410031201 * 920315729740941801850401 := rfl
  have hBridge15 : (q11EdgeS000G031082F04LogP3 * (q11EdgeS000G031082F04LogY ^ 2)) = N3.frac (149110105214955677875583169429756391663497244949363789156235020731149100563162821436977281) (717376886199562450210766016550855945147950295765890235328682083956793268553065179526128944361601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (717376886199562450210766016550855945147950295765890235328682083956793268553065179526128944361601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (717376886199562450210766016550855945147950295765890235328682083956793268553065179526128944361601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (149110105214955677875583169429756391663497244949363789156235020731149100563162821436977281 : Int) * 717376886199562450210766016550855945147950295765890235328682083956793268553065179526128944361601 = (149110105214955677875583169429756391663497244949363789156235020731149100563162821436977281 : Int) * 717376886199562450210766016550855945147950295765890235328682083956793268553065179526128944361601 := rfl
  have hBridge19 : (q11EdgeS000G031082F04LogP3 * (q11EdgeS000G031082F04LogY ^ 2)) = q11EdgeS000G031082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F04LogY ^ 2) 3 q11EdgeS000G031082F04LogP3 q11EdgeS000G031082F04LogP4 q11EdgeS000G031082F04LogP3_exact hBridge19
theorem q11EdgeS000G031082F04LogP5_exact : (q11EdgeS000G031082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G031082F04LogP5 := by
  have hBridge1 : q11EdgeS000G031082F04LogP5 = N3.frac (2930109468345845926815104326041110704868660630060389901026500474188298309840993013277383711144390653318663423649) (660213232522034878513281198842558963847292532633894835473521071508291753707833139345430964537420752249842020597450852001) := rfl
  have hBridge2 : q11EdgeS000G031082F04LogP4 = N3.frac (149110105214955677875583169429756391663497244949363789156235020731149100563162821436977281) (717376886199562450210766016550855945147950295765890235328682083956793268553065179526128944361601) := rfl
  have hBridge3 : q11EdgeS000G031082F04LogY = N3.frac (-140180751727) (959330876049) := rfl
  have hInt4 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140180751727 : Int) * (-140180751727 : Int) * (920315729740941801850401 : Int) = (19650643154746813482529 : Int) * 959330876049 * 959330876049 := rfl
  have hBridge8 : (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) = N3.frac (19650643154746813482529) (920315729740941801850401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F04LogY ^ 2) = (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) := pow_two q11EdgeS000G031082F04LogY
  have hBridge10 : (q11EdgeS000G031082F04LogY ^ 2) = N3.frac (19650643154746813482529) (920315729740941801850401) := hBridge9.trans hBridge8
  have hInt11 : (717376886199562450210766016550855945147950295765890235328682083956793268553065179526128944361601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (660213232522034878513281198842558963847292532633894835473521071508291753707833139345430964537420752249842020597450852001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (149110105214955677875583169429756391663497244949363789156235020731149100563162821436977281 : Int) * (19650643154746813482529 : Int) * (660213232522034878513281198842558963847292532633894835473521071508291753707833139345430964537420752249842020597450852001 : Int) = (2930109468345845926815104326041110704868660630060389901026500474188298309840993013277383711144390653318663423649 : Int) * 717376886199562450210766016550855945147950295765890235328682083956793268553065179526128944361601 * 920315729740941801850401 := rfl
  have hBridge15 : (q11EdgeS000G031082F04LogP4 * (q11EdgeS000G031082F04LogY ^ 2)) = N3.frac (2930109468345845926815104326041110704868660630060389901026500474188298309840993013277383711144390653318663423649) (660213232522034878513281198842558963847292532633894835473521071508291753707833139345430964537420752249842020597450852001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (660213232522034878513281198842558963847292532633894835473521071508291753707833139345430964537420752249842020597450852001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (660213232522034878513281198842558963847292532633894835473521071508291753707833139345430964537420752249842020597450852001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2930109468345845926815104326041110704868660630060389901026500474188298309840993013277383711144390653318663423649 : Int) * 660213232522034878513281198842558963847292532633894835473521071508291753707833139345430964537420752249842020597450852001 = (2930109468345845926815104326041110704868660630060389901026500474188298309840993013277383711144390653318663423649 : Int) * 660213232522034878513281198842558963847292532633894835473521071508291753707833139345430964537420752249842020597450852001 := rfl
  have hBridge19 : (q11EdgeS000G031082F04LogP4 * (q11EdgeS000G031082F04LogY ^ 2)) = q11EdgeS000G031082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F04LogY ^ 2) 4 q11EdgeS000G031082F04LogP4 q11EdgeS000G031082F04LogP5 q11EdgeS000G031082F04LogP4_exact hBridge19
theorem q11EdgeS000G031082F04LogP6_exact : (q11EdgeS000G031082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G031082F04LogP6 := by
  have hBridge1 : q11EdgeS000G031082F04LogP6 = N3.frac (57578535566809122222354572733910793722392675828371713775864374241251220340232913120193727990919874162331541358126972091552923786928321) (607604622873142619892731110915201365651023270745837019136459335206760847374634179804502010666412116904559251061335890241943658177698195793502401) := rfl
  have hBridge2 : q11EdgeS000G031082F04LogP5 = N3.frac (2930109468345845926815104326041110704868660630060389901026500474188298309840993013277383711144390653318663423649) (660213232522034878513281198842558963847292532633894835473521071508291753707833139345430964537420752249842020597450852001) := rfl
  have hBridge3 : q11EdgeS000G031082F04LogY = N3.frac (-140180751727) (959330876049) := rfl
  have hInt4 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140180751727 : Int) * (-140180751727 : Int) * (920315729740941801850401 : Int) = (19650643154746813482529 : Int) * 959330876049 * 959330876049 := rfl
  have hBridge8 : (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) = N3.frac (19650643154746813482529) (920315729740941801850401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F04LogY ^ 2) = (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) := pow_two q11EdgeS000G031082F04LogY
  have hBridge10 : (q11EdgeS000G031082F04LogY ^ 2) = N3.frac (19650643154746813482529) (920315729740941801850401) := hBridge9.trans hBridge8
  have hInt11 : (660213232522034878513281198842558963847292532633894835473521071508291753707833139345430964537420752249842020597450852001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (607604622873142619892731110915201365651023270745837019136459335206760847374634179804502010666412116904559251061335890241943658177698195793502401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2930109468345845926815104326041110704868660630060389901026500474188298309840993013277383711144390653318663423649 : Int) * (19650643154746813482529 : Int) * (607604622873142619892731110915201365651023270745837019136459335206760847374634179804502010666412116904559251061335890241943658177698195793502401 : Int) = (57578535566809122222354572733910793722392675828371713775864374241251220340232913120193727990919874162331541358126972091552923786928321 : Int) * 660213232522034878513281198842558963847292532633894835473521071508291753707833139345430964537420752249842020597450852001 * 920315729740941801850401 := rfl
  have hBridge15 : (q11EdgeS000G031082F04LogP5 * (q11EdgeS000G031082F04LogY ^ 2)) = N3.frac (57578535566809122222354572733910793722392675828371713775864374241251220340232913120193727990919874162331541358126972091552923786928321) (607604622873142619892731110915201365651023270745837019136459335206760847374634179804502010666412116904559251061335890241943658177698195793502401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (607604622873142619892731110915201365651023270745837019136459335206760847374634179804502010666412116904559251061335890241943658177698195793502401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (607604622873142619892731110915201365651023270745837019136459335206760847374634179804502010666412116904559251061335890241943658177698195793502401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57578535566809122222354572733910793722392675828371713775864374241251220340232913120193727990919874162331541358126972091552923786928321 : Int) * 607604622873142619892731110915201365651023270745837019136459335206760847374634179804502010666412116904559251061335890241943658177698195793502401 = (57578535566809122222354572733910793722392675828371713775864374241251220340232913120193727990919874162331541358126972091552923786928321 : Int) * 607604622873142619892731110915201365651023270745837019136459335206760847374634179804502010666412116904559251061335890241943658177698195793502401 := rfl
  have hBridge19 : (q11EdgeS000G031082F04LogP5 * (q11EdgeS000G031082F04LogY ^ 2)) = q11EdgeS000G031082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F04LogY ^ 2) 5 q11EdgeS000G031082F04LogP5 q11EdgeS000G031082F04LogP6 q11EdgeS000G031082F04LogP5_exact hBridge19
def q11EdgeS000G031082F04LogPositive : QI := ⟨((2124547322477 : Rat) / 549755813888), ((4249094645019 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G031082F04LogPositive_exact : logPos q11EdgeS000G031082F04LogArgument q11EdgeS000G031082F04LogK = q11EdgeS000G031082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G031082F04LogArgument q11EdgeS000G031082F04LogK q11EdgeS000G031082F04LogDown q11EdgeS000G031082F04LogUp q11EdgeS000G031082F04LogY q11EdgeS000G031082F04LogH0 q11EdgeS000G031082F04LogP6 q11EdgeS000G031082F04LogPositive
    q11EdgeS000G031082F04LogDown_exact q11EdgeS000G031082F04LogUp_exact q11EdgeS000G031082F04LogY_exact q11EdgeS000G031082F04LogH0_exact q11EdgeS000G031082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F04LogDown = N3.frac (409575062161) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G031082F04LogUp = N3.frac (819150124323) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G031082F04LogY = N3.frac (-140180751727) (959330876049) := rfl
  have hBridge7 : q11EdgeS000G031082F04LogH0 = N3.frac (36573533602834657914391311219285696410573748386298914449665067449423303858734283132810148663630195690333719091221107736596) (36311727788711918318230465936340743011601089294864215951043658932956046453930822663998703049558141373741311132859796860055) := rfl
  have hBridge8 : q11EdgeS000G031082F04LogP6 = N3.frac (57578535566809122222354572733910793722392675828371713775864374241251220340232913120193727990919874162331541358126972091552923786928321) (607604622873142619892731110915201365651023270745837019136459335206760847374634179804502010666412116904559251061335890241943658177698195793502401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409575062161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409575062160 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G031082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (959330876049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959330876048 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140180751727 : Int) * 1 < (0 : Int) * 959330876049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140180751726 rfl
  have hBridge16 : q11EdgeS000G031082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G031082F04LogY) = N3.frac (140180751727) (959330876049) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140180751727) (959330876049))
  have hInt18 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36311727788711918318230465936340743011601089294864215951043658932956046453930822663998703049558141373741311132859796860055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34834961630397822173515363654191218058690847563364763964816233019999088601860996025897139769932419626431444333788265552448742604322695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140180751727 : Int) * (36573533602834657914391311219285696410573748386298914449665067449423303858734283132810148663630195690333719091221107736596 : Int) * (34834961630397822173515363654191218058690847563364763964816233019999088601860996025897139769932419626431444333788265552448742604322695 : Int) = (-5126905433758057004528264018356677862812933680163535014878111658432317287549311624303783217642305296607096449703026168885682788101292 : Int) * 959330876049 * 36311727788711918318230465936340743011601089294864215951043658932956046453930822663998703049558141373741311132859796860055 := rfl
  have hBridge22 : (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogH0) = N3.frac (-5126905433758057004528264018356677862812933680163535014878111658432317287549311624303783217642305296607096449703026168885682788101292) (34834961630397822173515363654191218058690847563364763964816233019999088601860996025897139769932419626431444333788265552448742604322695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34834961630397822173515363654191218058690847563364763964816233019999088601860996025897139769932419626431444333788265552448742604322695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34834961630397822173515363654191218058690847563364763964816233019999088601860996025897139769932419626431444333788265552448742604322695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5126905433758057004528264018356677862812933680163535014878111658432317287549311624303783217642305296607096449703026168885682788101292 : Int) * (34834961630397822173515363654191218058690847563364763964816233019999088601860996025897139769932419626431444333788265552448742604322695 : Int) = (-10253810867516114009056528036713355725625867360327070029756223316864634575098623248607566435284610593214192899406052337771365576202584 : Int) * 1 * 34834961630397822173515363654191218058690847563364763964816233019999088601860996025897139769932419626431444333788265552448742604322695 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogH0)) = N3.frac (-10253810867516114009056528036713355725625867360327070029756223316864634575098623248607566435284610593214192899406052337771365576202584) (34834961630397822173515363654191218058690847563364763964816233019999088601860996025897139769932419626431444333788265552448742604322695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (607604622873142619892731110915201365651023270745837019136459335206760847374634179804502010666412116904559251061335890241943658177698195793502401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (582893875152314172935412751041477112261237331537889141187954311519966032259541389412751497446791078409719428442898692618049120164111013084907385053314893649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140180751727 : Int) * (57578535566809122222354572733910793722392675828371713775864374241251220340232913120193727990919874162331541358126972091552923786928321 : Int) * (582893875152314172935412751041477112261237331537889141187954311519966032259541389412751497446791078409719428442898692618049120164111013084907385053314893649 : Int) = (8071402399095108783850684849775512608564237850700169271483949570337051320349962463455837893637709390299879894584829468508238323256351614045960367 : Int) * 959330876049 * 607604622873142619892731110915201365651023270745837019136459335206760847374634179804502010666412116904559251061335890241943658177698195793502401 := rfl
  have hBridge32 : ((-q11EdgeS000G031082F04LogY) * q11EdgeS000G031082F04LogP6) = N3.frac (8071402399095108783850684849775512608564237850700169271483949570337051320349962463455837893637709390299879894584829468508238323256351614045960367) (582893875152314172935412751041477112261237331537889141187954311519966032259541389412751497446791078409719428442898692618049120164111013084907385053314893649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (959330876049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140180751727 : Int) * (-140180751727 : Int) * (920315729740941801850401 : Int) = (19650643154746813482529 : Int) * 959330876049 * 959330876049 := rfl
  have hBridge37 : (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) = N3.frac (19650643154746813482529) (920315729740941801850401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G031082F04LogY ^ 2) = (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogY) := pow_two q11EdgeS000G031082F04LogY
  have hBridge39 : (q11EdgeS000G031082F04LogY ^ 2) = N3.frac (19650643154746813482529) (920315729740941801850401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 920315729740941801850401 - (19650643154746813482529 : Int) * 1) * (920315729740941801850401 : Int) = (900665086586194988367872 : Int) * 1 * 920315729740941801850401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G031082F04LogY ^ 2)) = N3.frac (900665086586194988367872) (920315729740941801850401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (582893875152314172935412751041477112261237331537889141187954311519966032259541389412751497446791078409719428442898692618049120164111013084907385053314893649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (920315729740941801850401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (570447886055800629997240740673656142308640842652456582518983091162944098948094554949495521513687869158848268530311726663079143242400453287149541508910153728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (900665086586194988367872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8071402399095108783850684849775512608564237850700169271483949570337051320349962463455837893637709390299879894584829468508238323256351614045960367 : Int) * 920315729740941801850401 * (570447886055800629997240740673656142308640842652456582518983091162944098948094554949495521513687869158848268530311726663079143242400453287149541508910153728 : Int) = (8071402399095108783850684849775512608564237850700169271483949570337051320349962463455837893637709390299879894584829468508238323256351614045960367 : Int) * 582893875152314172935412751041477112261237331537889141187954311519966032259541389412751497446791078409719428442898692618049120164111013084907385053314893649 * (900665086586194988367872 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G031082F04LogY) * q11EdgeS000G031082F04LogP6) / ((1 : Rat) - (q11EdgeS000G031082F04LogY ^ 2))) = N3.frac (8071402399095108783850684849775512608564237850700169271483949570337051320349962463455837893637709390299879894584829468508238323256351614045960367) (570447886055800629997240740673656142308640842652456582518983091162944098948094554949495521513687869158848268530311726663079143242400453287149541508910153728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (570447886055800629997240740673656142308640842652456582518983091162944098948094554949495521513687869158848268530311726663079143242400453287149541508910153728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (285223943027900314998620370336828071154320421326228291259491545581472049474047277474747760756843934579424134265155863331539571621200226643574770754455076864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8071402399095108783850684849775512608564237850700169271483949570337051320349962463455837893637709390299879894584829468508238323256351614045960367 : Int) * (285223943027900314998620370336828071154320421326228291259491545581472049474047277474747760756843934579424134265155863331539571621200226643574770754455076864 : Int) = (8071402399095108783850684849775512608564237850700169271483949570337051320349962463455837893637709390299879894584829468508238323256351614045960367 : Int) * 1 * 570447886055800629997240740673656142308640842652456582518983091162944098948094554949495521513687869158848268530311726663079143242400453287149541508910153728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G031082F04LogY) * q11EdgeS000G031082F04LogP6) / ((1 : Rat) - (q11EdgeS000G031082F04LogY ^ 2)))) = N3.frac (8071402399095108783850684849775512608564237850700169271483949570337051320349962463455837893637709390299879894584829468508238323256351614045960367) (285223943027900314998620370336828071154320421326228291259491545581472049474047277474747760756843934579424134265155863331539571621200226643574770754455076864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G031082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G031082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G031082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G031082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819150124323 : Int) * 549755813888 - (409575062161 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G031082F04LogUp - q11EdgeS000G031082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819150124322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409575062161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (819150124322 : Int) = (1 : Int) * 1099511627776 * (409575062161 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G031082F04LogUp - q11EdgeS000G031082F04LogDown) / q11EdgeS000G031082F04LogDown) = N3.frac (1) (819150124322) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (34834961630397822173515363654191218058690847563364763964816233019999088601860996025897139769932419626431444333788265552448742604322695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (285223943027900314998620370336828071154320421326228291259491545581472049474047277474747760756843934579424134265155863331539571621200226643574770754455076864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15687316866534517324924120368525543913487623172942556019272035006980962721072600261111126841626416401868327384583572483234676439166012465396612391495029227520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-10253810867516114009056528036713355725625867360327070029756223316864634575098623248607566435284610593214192899406052337771365576202584 : Int) * 285223943027900314998620370336828071154320421326228291259491545581472049474047277474747760756843934579424134265155863331539571621200226643574770754455076864 - (8071402399095108783850684849775512608564237850700169271483949570337051320349962463455837893637709390299879894584829468508238323256351614045960367 : Int) * 34834961630397822173515363654191218058690847563364763964816233019999088601860996025897139769932419626431444333788265552448742604322695) * (15687316866534517324924120368525543913487623172942556019272035006980962721072600261111126841626416401868327384583572483234676439166012465396612391495029227520 : Int) = (-4617624726858861118231566261035916130993606408900220943664693811164337339409058329161589239555591778833273930026007611183793447060703481813368644121422310809 : Int) * 34834961630397822173515363654191218058690847563364763964816233019999088601860996025897139769932419626431444333788265552448742604322695 * 285223943027900314998620370336828071154320421326228291259491545581472049474047277474747760756843934579424134265155863331539571621200226643574770754455076864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082F04LogY) * q11EdgeS000G031082F04LogP6) / ((1 : Rat) - (q11EdgeS000G031082F04LogY ^ 2))))) = N3.frac (-4617624726858861118231566261035916130993606408900220943664693811164337339409058329161589239555591778833273930026007611183793447060703481813368644121422310809) (15687316866534517324924120368525543913487623172942556019272035006980962721072600261111126841626416401868327384583572483234676439166012465396612391495029227520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G031082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15687316866534517324924120368525543913487623172942556019272035006980962721072600261111126841626416401868327384583572483234676439166012465396612391495029227520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1496059118894054157726680790760568991993677441877608873297885418603988906962642694579231914675370826899368990381581543277232784191704985179578055524352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4617624726858861118231566261035916130993606408900220943664693811164337339409058329161589239555591778833273930026007611183793447060703481813368644121422310809 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 15687316866534517324924120368525543913487623172942556019272035006980962721072600261111126841626416401868327384583572483234676439166012465396612391495029227520) * (1496059118894054157726680790760568991993677441877608873297885418603988906962642694579231914675370826899368990381581543277232784191704985179578055524352000000000000000000000 : Int) = (5781563950793685741509187641105712436047609321851995326984142255020645441612797155728749723223695807005655226098015899735632244489860795413002384603986876936454891369521079 : Int) * 15687316866534517324924120368525543913487623172942556019272035006980962721072600261111126841626416401868327384583572483234676439166012465396612391495029227520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082F04LogY) * q11EdgeS000G031082F04LogP6) / ((1 : Rat) - (q11EdgeS000G031082F04LogY ^ 2))))) + ((q11EdgeS000G031082F04LogK : Rat) * L2.lo)) = N3.frac (5781563950793685741509187641105712436047609321851995326984142255020645441612797155728749723223695807005655226098015899735632244489860795413002384603986876936454891369521079) (1496059118894054157726680790760568991993677441877608873297885418603988906962642694579231914675370826899368990381581543277232784191704985179578055524352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (34834961630397822173515363654191218058690847563364763964816233019999088601860996025897139769932419626431444333788265552448742604322695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (285223943027900314998620370336828071154320421326228291259491545581472049474047277474747760756843934579424134265155863331539571621200226643574770754455076864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5229105622178172441641373456175181304495874390980852006424011668993654240357533420370375613875472133956109128194524161078225479722004155132204130498343075840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-10253810867516114009056528036713355725625867360327070029756223316864634575098623248607566435284610593214192899406052337771365576202584 : Int) * 285223943027900314998620370336828071154320421326228291259491545581472049474047277474747760756843934579424134265155863331539571621200226643574770754455076864 + (8071402399095108783850684849775512608564237850700169271483949570337051320349962463455837893637709390299879894584829468508238323256351614045960367 : Int) * 34834961630397822173515363654191218058690847563364763964816233019999088601860996025897139769932419626431444333788265552448742604322695) * (5229105622178172441641373456175181304495874390980852006424011668993654240357533420370375613875472133956109128194524161078225479722004155132204130498343075840 : Int) = (-1539208241990335618110368098270780265839433340652718260029225063767034295557327561307697789525149870177708632364340274259820735174932422085056655525455556813 : Int) * 34834961630397822173515363654191218058690847563364763964816233019999088601860996025897139769932419626431444333788265552448742604322695 * 285223943027900314998620370336828071154320421326228291259491545581472049474047277474747760756843934579424134265155863331539571621200226643574770754455076864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082F04LogY) * q11EdgeS000G031082F04LogP6) / ((1 : Rat) - (q11EdgeS000G031082F04LogY ^ 2))))) = N3.frac (-1539208241990335618110368098270780265839433340652718260029225063767034295557327561307697789525149870177708632364340274259820735174932422085056655525455556813) (5229105622178172441641373456175181304495874390980852006424011668993654240357533420370375613875472133956109128194524161078225479722004155132204130498343075840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5229105622178172441641373456175181304495874390980852006424011668993654240357533420370375613875472133956109128194524161078225479722004155132204130498343075840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819150124322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5229105622178172441641373456175181304495874390980852006424011668993654240357533420370375613875472133956109128194524161078225479722004155132204130498343075840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1539208241990335618110368098270780265839433340652718260029225063767034295557327561307697789525149870177708632364340274259820735174932422085056655525455556813 : Int) * 819150124322 + (1 : Int) * 5229105622178172441641373456175181304495874390980852006424011668993654240357533420370375613875472133956109128194524161078225479722004155132204130498343075840) * (5229105622178172441641373456175181304495874390980852006424011668993654240357533420370375613875472133956109128194524161078225479722004155132204130498343075840 : Int) = (-1539208241983952043882742562880705721871505945030639036611233684611934774897239608262586350904596731644511802223511619727568357219248977937776107546550694093 : Int) * 5229105622178172441641373456175181304495874390980852006424011668993654240357533420370375613875472133956109128194524161078225479722004155132204130498343075840 * 819150124322 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082F04LogY) * q11EdgeS000G031082F04LogP6) / ((1 : Rat) - (q11EdgeS000G031082F04LogY ^ 2))))) + ((q11EdgeS000G031082F04LogUp - q11EdgeS000G031082F04LogDown) / q11EdgeS000G031082F04LogDown)) = N3.frac (-1539208241983952043882742562880705721871505945030639036611233684611934774897239608262586350904596731644511802223511619727568357219248977937776107546550694093) (5229105622178172441641373456175181304495874390980852006424011668993654240357533420370375613875472133956109128194524161078225479722004155132204130498343075840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G031082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5229105622178172441641373456175181304495874390980852006424011668993654240357533420370375613875472133956109128194524161078225479722004155132204130498343075840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (498686372964684719242226930253522997331225813959202957765961806201329635654214231526410638225123608966456330127193847759077594730568328393192685174784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1539208241983952043882742562880705721871505945030639036611233684611934774897239608262586350904596731644511802223511619727568357219248977937776107546550694093 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 5229105622178172441641373456175181304495874390980852006424011668993654240357533420370375613875472133956109128194524161078225479722004155132204130498343075840) * (498686372964684719242226930253522997331225813959202957765961806201329635654214231526410638225123608966456330127193847759077594730568328393192685174784000000000000000000000 : Int) = (1927187983626728159191285510800477387197469495732696393877320543555306482209484596826871575068103082362302927271994350790157365916330360317525617742597825941326806261566147 : Int) * 5229105622178172441641373456175181304495874390980852006424011668993654240357533420370375613875472133956109128194524161078225479722004155132204130498343075840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082F04LogY) * q11EdgeS000G031082F04LogP6) / ((1 : Rat) - (q11EdgeS000G031082F04LogY ^ 2))))) + ((q11EdgeS000G031082F04LogUp - q11EdgeS000G031082F04LogDown) / q11EdgeS000G031082F04LogDown)) + ((q11EdgeS000G031082F04LogK : Rat) * L2.hi)) = N3.frac (1927187983626728159191285510800477387197469495732696393877320543555306482209484596826871575068103082362302927271994350790157365916330360317525617742597825941326806261566147) (498686372964684719242226930253522997331225813959202957765961806201329635654214231526410638225123608966456330127193847759077594730568328393192685174784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1496059118894054157726680790760568991993677441877608873297885418603988906962642694579231914675370826899368990381581543277232784191704985179578055524352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249094644954 : Int) * 1496059118894054157726680790760568991993677441877608873297885418603988906962642694579231914675370826899368990381581543277232784191704985179578055524352000000000000000000000 ≤ (5781563950793685741509187641105712436047609321851995326984142255020645441612797155728749723223695807005655226098015899735632244489860795413002384603986876936454891369521079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 881852322070243741891704392476706795061422317721213914803267035256168543117278793424821043190249212407110229681394470897652018665316321523052458824301724499375484833890304 rfl
  have hInt115 : (5781563950793685741509187641105712436047609321851995326984142255020645441612797155728749723223695807005655226098015899735632244489860795413002384603986876936454891369521079 : Int) * 1099511627776 < ((4249094644954 : Int)+1) * 1496059118894054157726680790760568991993677441877608873297885418603988906962642694579231914675370826899368990381581543277232784191704985179578055524352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 614206796823810415834976398283862196932255124156394958494618383347820363845363901154410871485121614492258760700187072379580765526388663656525596700050275500624515166109695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082F04LogY) * q11EdgeS000G031082F04LogP6) / ((1 : Rat) - (q11EdgeS000G031082F04LogY ^ 2))))) + ((q11EdgeS000G031082F04LogK : Rat) * L2.lo))) = N3.frac (4249094644954) 1099511627776 := root129_rdn_cert (4249094644954 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (498686372964684719242226930253522997331225813959202957765961806201329635654214231526410638225123608966456330127193847759077594730568328393192685174784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249094645019 : Int)-1) * 498686372964684719242226930253522997331225813959202957765961806201329635654214231526410638225123608966456330127193847759077594730568328393192685174784000000000000000000000 < (1927187983626728159191285510800477387197469495732696393877320543555306482209484596826871575068103082362302927271994350790157365916330360317525617742597825941326806261566147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80144934627155572803375666344796669385296854882823649435277286968097779675174839954575334242885013632490402830930029059357606024465244320630410840844221837983515066499071 rfl
  have hInt119 : (1927187983626728159191285510800477387197469495732696393877320543555306482209484596826871575068103082362302927271994350790157365916330360317525617742597825941326806261566147 : Int) * 1099511627776 ≤ (4249094645019 : Int) * 498686372964684719242226930253522997331225813959202957765961806201329635654214231526410638225123608966456330127193847759077594730568328393192685174784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 418541438337529146438851263908726327945928959076379308330684519233231855979039391571835303982238595333965927296263818699719988706103084072562274333939778162016484933500928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082F04LogY) * q11EdgeS000G031082F04LogP6) / ((1 : Rat) - (q11EdgeS000G031082F04LogY ^ 2))))) + ((q11EdgeS000G031082F04LogUp - q11EdgeS000G031082F04LogDown) / q11EdgeS000G031082F04LogDown)) + ((q11EdgeS000G031082F04LogK : Rat) * L2.hi))) = N3.frac (4249094645019) 1099511627776 := root129_rup_cert (4249094645019 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G031082F04LogPositive.lo = N3.frac (2124547322477) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G031082F04LogPositive.hi = N3.frac (4249094645019) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249094644954 : Int) * 549755813888 = (2124547322477 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082F04LogY) * q11EdgeS000G031082F04LogP6) / ((1 : Rat) - (q11EdgeS000G031082F04LogY ^ 2))))) + ((q11EdgeS000G031082F04LogK : Rat) * L2.lo))) = q11EdgeS000G031082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249094645019 : Int) * 1099511627776 = (4249094645019 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G031082F04LogY * q11EdgeS000G031082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082F04LogY) * q11EdgeS000G031082F04LogP6) / ((1 : Rat) - (q11EdgeS000G031082F04LogY ^ 2))))) + ((q11EdgeS000G031082F04LogUp - q11EdgeS000G031082F04LogDown) / q11EdgeS000G031082F04LogDown)) + ((q11EdgeS000G031082F04LogK : Rat) * L2.hi))) = q11EdgeS000G031082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G031082F04LogValue : QI := ⟨((2124547322477 : Rat) / 549755813888), ((4249094645019 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G031082F04LogValue_exact : logI q11EdgeS000G031082F04LogArgument = q11EdgeS000G031082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G031082F04LogArgument q11EdgeS000G031082F04LogK q11EdgeS000G031082F04LogPositive q11EdgeS000G031082F04LogValue q11EdgeS000G031082F04LogK_exact q11EdgeS000G031082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F04LogArgument = N3.frac (1193412865585854430964904073997103782840019401) (25029205641900528618149519113985010025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25029205641900528618149519113985010025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25029205641900528618149519113985010024999999 rfl
  have hInt7 : (0 : Int) * 25029205641900528618149519113985010025000000 < (1193412865585854430964904073997103782840019401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1193412865585854430964904073997103782840019400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G031082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082F04LogPositive.lo = N3.frac (2124547322477) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G031082F04LogPositive.hi = N3.frac (4249094645019) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G031082F04LogValue.lo = N3.frac (2124547322477) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G031082F04LogValue.hi = N3.frac (4249094645019) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2124547322477 : Int) * 549755813888 = (2124547322477 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G031082F04LogPositive.lo = q11EdgeS000G031082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4249094645019 : Int) * 1099511627776 = (4249094645019 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G031082F04LogPositive.hi = q11EdgeS000G031082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G031082F04AtanMagnitude : Rat := ((34544700162032700691549 : Rat) / 276688093550000000000)
def q11EdgeS000G031082F04AtanReduced : Rat := ((276688093550000000000 : Rat) / 34544700162032700691549)
def q11EdgeS000G031082F04AtanRatio : Rat := ((276688093550000000000 : Rat) / 34544700162032700691549)
def q11EdgeS000G031082F04AtanDown : Rat := ((2201653037 : Rat) / 274877906944)
def q11EdgeS000G031082F04AtanUp : Rat := ((8806612149 : Rat) / 1099511627776)
def q11EdgeS000G031082F04AtanIndex : Nat := 0
theorem q11EdgeS000G031082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G031082F04AtanArgument = q11EdgeS000G031082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G031082F04AtanArgument = N3.frac (34544700162032700691549) (276688093550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (0 : Int) * 276688093550000000000 ≤ (34544700162032700691549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34544700162032700691549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G031082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G031082F04AtanMagnitude = N3.frac (34544700162032700691549) (276688093550000000000) := rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34544700162032700691549 : Int) * 276688093550000000000 = (34544700162032700691549 : Int) * 276688093550000000000 := rfl
  have hBridge11 : q11EdgeS000G031082F04AtanArgument = q11EdgeS000G031082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G031082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G031082F04AtanMagnitude = q11EdgeS000G031082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G031082F04AtanMagnitude = N3.frac (34544700162032700691549) (276688093550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (1 : Int) * 276688093550000000000 < (34544700162032700691549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34268012068482700691548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G031082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34544700162032700691549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34544700162032700691549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 276688093550000000000 * (34544700162032700691549 : Int) = (276688093550000000000 : Int) * 1 * (34544700162032700691549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G031082F04AtanMagnitude) = N3.frac (276688093550000000000) (34544700162032700691549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G031082F04AtanReduced = N3.frac (276688093550000000000) (34544700162032700691549) := rfl
  have hInt14 : (34544700162032700691549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34544700162032700691549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (276688093550000000000 : Int) * 34544700162032700691549 = (276688093550000000000 : Int) * 34544700162032700691549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G031082F04AtanMagnitude) = q11EdgeS000G031082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G031082F04AtanIndex_exact : atIdx q11EdgeS000G031082F04AtanReduced = q11EdgeS000G031082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G031082F04AtanReduced = N3.frac (276688093550000000000) (34544700162032700691549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34544700162032700691549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34544700162032700691548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (276688093550000000000 : Int) * 8 < (1 : Int) * 34544700162032700691549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32331195413632700691548 rfl
  have hBridge13 : q11EdgeS000G031082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G031082F04AtanIndex]
theorem q11EdgeS000G031082F04AtanRatio_exact : (q11EdgeS000G031082F04AtanReduced - (q11EdgeS000G031082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G031082F04AtanReduced * ((q11EdgeS000G031082F04AtanIndex : Rat) / 4)) = q11EdgeS000G031082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G031082F04AtanReduced = N3.frac (276688093550000000000) (34544700162032700691549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G031082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G031082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G031082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G031082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34544700162032700691549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34544700162032700691549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((276688093550000000000 : Int) * 1 - (0 : Int) * 34544700162032700691549) * (34544700162032700691549 : Int) = (276688093550000000000 : Int) * 34544700162032700691549 * 1 := rfl
  have hBridge16 : (q11EdgeS000G031082F04AtanReduced - ((q11EdgeS000G031082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (276688093550000000000) (34544700162032700691549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34544700162032700691549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (276688093550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34544700162032700691549 * 1 := rfl
  have hBridge22 : (q11EdgeS000G031082F04AtanReduced * ((q11EdgeS000G031082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G031082F04AtanReduced * ((q11EdgeS000G031082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34544700162032700691549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34544700162032700691549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (276688093550000000000 : Int) * 1 * (34544700162032700691549 : Int) = (276688093550000000000 : Int) * 34544700162032700691549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082F04AtanReduced - ((q11EdgeS000G031082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082F04AtanReduced * ((q11EdgeS000G031082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (276688093550000000000) (34544700162032700691549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G031082F04AtanRatio = N3.frac (276688093550000000000) (34544700162032700691549) := rfl
  have hInt35 : (34544700162032700691549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34544700162032700691549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (276688093550000000000 : Int) * 34544700162032700691549 = (276688093550000000000 : Int) * 34544700162032700691549 := rfl
  have hBridge38 : ((q11EdgeS000G031082F04AtanReduced - ((q11EdgeS000G031082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082F04AtanReduced * ((q11EdgeS000G031082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G031082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G031082F04AtanDown_exact : rdn q11EdgeS000G031082F04AtanRatio = q11EdgeS000G031082F04AtanDown := by
  have hBridge1 : q11EdgeS000G031082F04AtanRatio = N3.frac (276688093550000000000) (34544700162032700691549) := rfl
  have hInt2 : 0 < (34544700162032700691549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8806612148 : Int) * 34544700162032700691549 ≤ (276688093550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29423916161356575662748 rfl
  have hInt4 : (276688093550000000000 : Int) * 1099511627776 < ((8806612148 : Int)+1) * 34544700162032700691549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5120784000676125028800 rfl
  have hBridge5 : (rdn q11EdgeS000G031082F04AtanRatio) = N3.frac (8806612148) 1099511627776 := root129_rdn_cert (8806612148 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082F04AtanDown = N3.frac (2201653037) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8806612148 : Int) * 274877906944 = (2201653037 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G031082F04AtanRatio) = q11EdgeS000G031082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G031082F04AtanUp_exact : rup q11EdgeS000G031082F04AtanRatio = q11EdgeS000G031082F04AtanUp := by
  have hBridge1 : q11EdgeS000G031082F04AtanRatio = N3.frac (276688093550000000000) (34544700162032700691549) := rfl
  have hInt2 : 0 < (34544700162032700691549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8806612149 : Int)-1) * 34544700162032700691549 < (276688093550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29423916161356575662747 rfl
  have hInt4 : (276688093550000000000 : Int) * 1099511627776 ≤ (8806612149 : Int) * 34544700162032700691549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5120784000676125028801 rfl
  have hBridge5 : (rup q11EdgeS000G031082F04AtanRatio) = N3.frac (8806612149) 1099511627776 := root129_rup_cert (8806612149 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082F04AtanUp = N3.frac (8806612149) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8806612149 : Int) * 1099511627776 = (8806612149 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G031082F04AtanRatio) = q11EdgeS000G031082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G031082F04AtanH0 : Rat := ((8532814501009424466086775708778363510200684898805995391843302938616660104011813910083087423971978452608427591267337453 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G031082F04AtanH1 : Rat := ((37642975903658800109740160346487913900340428458028542161210284560241538181417545482439134132123 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G031082F04AtanH2 : Rat := ((298918191166852838111996918125629786820809531738366583021732287891156253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G031082F04AtanH3 : Rat := ((565161886555161226875643861328061204164963436079 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G031082F04AtanH4 : Rat := ((831092875500199575700175 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G031082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082F04AtanP1 : Rat := ((4847276095331323369 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G031082F04AtanP2 : Rat := ((23496085544370480717646903284845510161 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G031082F04AtanP3 : Rat := ((113892013793086895227181305598928926920247082366066252409 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G031082F04AtanP4 : Rat := ((552066035908375469204605555896997575609371348705300042130327424880354245921 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G031082F04AtanP5 : Rat := ((2676016498902992401087531110777528293620171850292839237245942799259911390869067949167000227849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G031082F04AtanP6 : Rat := ((12971390805844695591674365802350429832366322903451454928178279299249668226609918893592090798119942228769698303281 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G031082F04AtanH6_exact : hsum (-q11EdgeS000G031082F04AtanDown ^ 2) 6 0 = q11EdgeS000G031082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G031082F04AtanDown = N3.frac (2201653037) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2201653037 : Int) * (2201653037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4847276095331323369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F04AtanDown ^ 2) = (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) := pow_two q11EdgeS000G031082F04AtanDown
  have hBridge8 : (q11EdgeS000G031082F04AtanDown ^ 2) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F04AtanDown ^ 2)) = N3.frac (-4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G031082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G031082F04AtanH5_exact : hsum (-q11EdgeS000G031082F04AtanDown ^ 2) 5 1 = q11EdgeS000G031082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G031082F04AtanDown = N3.frac (2201653037) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2201653037 : Int) * (2201653037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4847276095331323369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F04AtanDown ^ 2) = (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) := pow_two q11EdgeS000G031082F04AtanDown
  have hBridge8 : (q11EdgeS000G031082F04AtanDown ^ 2) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F04AtanDown ^ 2)) = N3.frac (-4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4847276095331323369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F04AtanDown ^ 2)) * q11EdgeS000G031082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082F04AtanDown ^ 2)) * q11EdgeS000G031082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082F04AtanDown ^ 2)) * q11EdgeS000G031082F04AtanH6)) = q11EdgeS000G031082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F04AtanDown ^ 2) 5 0 q11EdgeS000G031082F04AtanH6 q11EdgeS000G031082F04AtanH5 q11EdgeS000G031082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a2a2eca6a05f9705 : q11EdgeS000G031082F04AtanH4 = N3.frac (831092875500199575700175) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G031082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F04AtanH4_exact : hsum (-q11EdgeS000G031082F04AtanDown ^ 2) 4 2 = q11EdgeS000G031082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G031082F04AtanDown = N3.frac (2201653037) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2201653037 : Int) * (2201653037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4847276095331323369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F04AtanDown ^ 2) = (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) := pow_two q11EdgeS000G031082F04AtanDown
  have hBridge8 : (q11EdgeS000G031082F04AtanDown ^ 2) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F04AtanDown ^ 2)) = N3.frac (-4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F04AtanH4 = N3.frac (831092875500199575700175) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a2a2eca6a05f9705
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4847276095331323369 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-4847276095331323369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F04AtanDown ^ 2)) * q11EdgeS000G031082F04AtanH5) = N3.frac (-4847276095331323369) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-4847276095331323369 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831092875500199575700175 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082F04AtanDown ^ 2)) * q11EdgeS000G031082F04AtanH5)) = N3.frac (831092875500199575700175) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831092875500199575700175 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831092875500199575700175 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082F04AtanDown ^ 2)) * q11EdgeS000G031082F04AtanH5)) = q11EdgeS000G031082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F04AtanDown ^ 2) 4 1 q11EdgeS000G031082F04AtanH5 q11EdgeS000G031082F04AtanH4 q11EdgeS000G031082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d8c16f91ea4dce51 : q11EdgeS000G031082F04AtanH3 = N3.frac (565161886555161226875643861328061204164963436079) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G031082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F04AtanH3_exact : hsum (-q11EdgeS000G031082F04AtanDown ^ 2) 3 3 = q11EdgeS000G031082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G031082F04AtanDown = N3.frac (2201653037) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2201653037 : Int) * (2201653037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4847276095331323369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F04AtanDown ^ 2) = (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) := pow_two q11EdgeS000G031082F04AtanDown
  have hBridge8 : (q11EdgeS000G031082F04AtanDown ^ 2) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F04AtanDown ^ 2)) = N3.frac (-4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F04AtanH3 = N3.frac (565161886555161226875643861328061204164963436079) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d8c16f91ea4dce51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F04AtanH4 = N3.frac (831092875500199575700175) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a2a2eca6a05f9705
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4847276095331323369 : Int) * (831092875500199575700175 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-4028536628412289062483224848409977514889575 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F04AtanDown ^ 2)) * q11EdgeS000G031082F04AtanH4) = N3.frac (-4028536628412289062483224848409977514889575) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-4028536628412289062483224848409977514889575 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565161886555161226875643861328061204164963436079 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082F04AtanDown ^ 2)) * q11EdgeS000G031082F04AtanH4)) = N3.frac (565161886555161226875643861328061204164963436079) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565161886555161226875643861328061204164963436079 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565161886555161226875643861328061204164963436079 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082F04AtanDown ^ 2)) * q11EdgeS000G031082F04AtanH4)) = q11EdgeS000G031082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F04AtanDown ^ 2) 3 2 q11EdgeS000G031082F04AtanH4 q11EdgeS000G031082F04AtanH3 q11EdgeS000G031082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_850061caf705b6fa : q11EdgeS000G031082F04AtanH2 = N3.frac (298918191166852838111996918125629786820809531738366583021732287891156253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G031082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F04AtanH2_exact : hsum (-q11EdgeS000G031082F04AtanDown ^ 2) 2 4 = q11EdgeS000G031082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G031082F04AtanDown = N3.frac (2201653037) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2201653037 : Int) * (2201653037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4847276095331323369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F04AtanDown ^ 2) = (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) := pow_two q11EdgeS000G031082F04AtanDown
  have hBridge8 : (q11EdgeS000G031082F04AtanDown ^ 2) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F04AtanDown ^ 2)) = N3.frac (-4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F04AtanH2 = N3.frac (298918191166852838111996918125629786820809531738366583021732287891156253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_850061caf705b6fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F04AtanH3 = N3.frac (565161886555161226875643861328061204164963436079) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d8c16f91ea4dce51
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4847276095331323369 : Int) * (565161886555161226875643861328061204164963436079 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-2739495702691186254189031848775617695825123752656929748908510430151 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F04AtanDown ^ 2)) * q11EdgeS000G031082F04AtanH3) = N3.frac (-2739495702691186254189031848775617695825123752656929748908510430151) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-2739495702691186254189031848775617695825123752656929748908510430151 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298918191166852838111996918125629786820809531738366583021732287891156253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082F04AtanDown ^ 2)) * q11EdgeS000G031082F04AtanH3)) = N3.frac (298918191166852838111996918125629786820809531738366583021732287891156253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298918191166852838111996918125629786820809531738366583021732287891156253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298918191166852838111996918125629786820809531738366583021732287891156253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082F04AtanDown ^ 2)) * q11EdgeS000G031082F04AtanH3)) = q11EdgeS000G031082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F04AtanDown ^ 2) 2 3 q11EdgeS000G031082F04AtanH3 q11EdgeS000G031082F04AtanH2 q11EdgeS000G031082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9a8b1ece484da9e0 : q11EdgeS000G031082F04AtanH1 = N3.frac (37642975903658800109740160346487913900340428458028542161210284560241538181417545482439134132123) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G031082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F04AtanH1_exact : hsum (-q11EdgeS000G031082F04AtanDown ^ 2) 1 5 = q11EdgeS000G031082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G031082F04AtanDown = N3.frac (2201653037) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2201653037 : Int) * (2201653037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4847276095331323369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F04AtanDown ^ 2) = (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) := pow_two q11EdgeS000G031082F04AtanDown
  have hBridge8 : (q11EdgeS000G031082F04AtanDown ^ 2) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F04AtanDown ^ 2)) = N3.frac (-4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F04AtanH1 = N3.frac (37642975903658800109740160346487913900340428458028542161210284560241538181417545482439134132123) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9a8b1ece484da9e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F04AtanH2 = N3.frac (298918191166852838111996918125629786820809531738366583021732287891156253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_850061caf705b6fa
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4847276095331323369 : Int) * (298918191166852838111996918125629786820809531738366583021732287891156253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-1448939002502764500715975317394515890707456917959750545590943827428238208916847830049376357 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F04AtanDown ^ 2)) * q11EdgeS000G031082F04AtanH2) = N3.frac (-1448939002502764500715975317394515890707456917959750545590943827428238208916847830049376357) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-1448939002502764500715975317394515890707456917959750545590943827428238208916847830049376357 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37642975903658800109740160346487913900340428458028542161210284560241538181417545482439134132123 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082F04AtanDown ^ 2)) * q11EdgeS000G031082F04AtanH2)) = N3.frac (37642975903658800109740160346487913900340428458028542161210284560241538181417545482439134132123) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37642975903658800109740160346487913900340428458028542161210284560241538181417545482439134132123 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37642975903658800109740160346487913900340428458028542161210284560241538181417545482439134132123 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082F04AtanDown ^ 2)) * q11EdgeS000G031082F04AtanH2)) = q11EdgeS000G031082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F04AtanDown ^ 2) 1 4 q11EdgeS000G031082F04AtanH2 q11EdgeS000G031082F04AtanH1 q11EdgeS000G031082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b0f73073f19657c2 : q11EdgeS000G031082F04AtanH0 = N3.frac (8532814501009424466086775708778363510200684898805995391843302938616660104011813910083087423971978452608427591267337453) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G031082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F04AtanH0_exact : hsum (-q11EdgeS000G031082F04AtanDown ^ 2) 0 6 = q11EdgeS000G031082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G031082F04AtanDown = N3.frac (2201653037) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2201653037 : Int) * (2201653037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4847276095331323369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F04AtanDown ^ 2) = (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) := pow_two q11EdgeS000G031082F04AtanDown
  have hBridge8 : (q11EdgeS000G031082F04AtanDown ^ 2) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F04AtanDown ^ 2)) = N3.frac (-4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F04AtanH0 = N3.frac (8532814501009424466086775708778363510200684898805995391843302938616660104011813910083087423971978452608427591267337453) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b0f73073f19657c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F04AtanH1 = N3.frac (37642975903658800109740160346487913900340428458028542161210284560241538181417545482439134132123) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9a8b1ece484da9e0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4847276095331323369 : Int) * (37642975903658800109740160346487913900340428458028542161210284560241538181417545482439134132123 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-182465897254938322403912908987854461896136954177902184249351740304017128050762951314611851536090853757782883482387 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F04AtanDown ^ 2)) * q11EdgeS000G031082F04AtanH1) = N3.frac (-182465897254938322403912908987854461896136954177902184249351740304017128050762951314611851536090853757782883482387) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-182465897254938322403912908987854461896136954177902184249351740304017128050762951314611851536090853757782883482387 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532814501009424466086775708778363510200684898805995391843302938616660104011813910083087423971978452608427591267337453 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082F04AtanDown ^ 2)) * q11EdgeS000G031082F04AtanH1)) = N3.frac (8532814501009424466086775708778363510200684898805995391843302938616660104011813910083087423971978452608427591267337453) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532814501009424466086775708778363510200684898805995391843302938616660104011813910083087423971978452608427591267337453 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532814501009424466086775708778363510200684898805995391843302938616660104011813910083087423971978452608427591267337453 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082F04AtanDown ^ 2)) * q11EdgeS000G031082F04AtanH1)) = q11EdgeS000G031082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F04AtanDown ^ 2) 0 5 q11EdgeS000G031082F04AtanH1 q11EdgeS000G031082F04AtanH0 q11EdgeS000G031082F04AtanH1_exact hBridge33
theorem q11EdgeS000G031082F04AtanP0_exact : (q11EdgeS000G031082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G031082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G031082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_044d51abd351d7e6 : q11EdgeS000G031082F04AtanP1 = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G031082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F04AtanP1_exact : (q11EdgeS000G031082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G031082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G031082F04AtanP1 = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_044d51abd351d7e6
  have hBridge2 : q11EdgeS000G031082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082F04AtanDown = N3.frac (2201653037) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2201653037 : Int) * (2201653037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4847276095331323369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F04AtanDown ^ 2) = (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) := pow_two q11EdgeS000G031082F04AtanDown
  have hBridge10 : (q11EdgeS000G031082F04AtanDown ^ 2) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4847276095331323369 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4847276095331323369 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F04AtanP0 * (q11EdgeS000G031082F04AtanDown ^ 2)) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4847276095331323369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (4847276095331323369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F04AtanP0 * (q11EdgeS000G031082F04AtanDown ^ 2)) = q11EdgeS000G031082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F04AtanDown ^ 2) 0 q11EdgeS000G031082F04AtanP0 q11EdgeS000G031082F04AtanP1 q11EdgeS000G031082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b1aa5d1e201fd28b : q11EdgeS000G031082F04AtanP2 = N3.frac (23496085544370480717646903284845510161) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G031082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F04AtanP2_exact : (q11EdgeS000G031082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G031082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G031082F04AtanP2 = N3.frac (23496085544370480717646903284845510161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b1aa5d1e201fd28b
  have hBridge2 : q11EdgeS000G031082F04AtanP1 = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_044d51abd351d7e6
  have hBridge3 : q11EdgeS000G031082F04AtanDown = N3.frac (2201653037) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2201653037 : Int) * (2201653037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4847276095331323369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F04AtanDown ^ 2) = (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) := pow_two q11EdgeS000G031082F04AtanDown
  have hBridge10 : (q11EdgeS000G031082F04AtanDown ^ 2) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4847276095331323369 : Int) * (4847276095331323369 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (23496085544370480717646903284845510161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F04AtanP1 * (q11EdgeS000G031082F04AtanDown ^ 2)) = N3.frac (23496085544370480717646903284845510161) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23496085544370480717646903284845510161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (23496085544370480717646903284845510161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F04AtanP1 * (q11EdgeS000G031082F04AtanDown ^ 2)) = q11EdgeS000G031082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F04AtanDown ^ 2) 1 q11EdgeS000G031082F04AtanP1 q11EdgeS000G031082F04AtanP2 q11EdgeS000G031082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b1da8f148a7ab89a : q11EdgeS000G031082F04AtanP3 = N3.frac (113892013793086895227181305598928926920247082366066252409) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G031082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F04AtanP3_exact : (q11EdgeS000G031082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G031082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G031082F04AtanP3 = N3.frac (113892013793086895227181305598928926920247082366066252409) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b1da8f148a7ab89a
  have hBridge2 : q11EdgeS000G031082F04AtanP2 = N3.frac (23496085544370480717646903284845510161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b1aa5d1e201fd28b
  have hBridge3 : q11EdgeS000G031082F04AtanDown = N3.frac (2201653037) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2201653037 : Int) * (2201653037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4847276095331323369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F04AtanDown ^ 2) = (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) := pow_two q11EdgeS000G031082F04AtanDown
  have hBridge10 : (q11EdgeS000G031082F04AtanDown ^ 2) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23496085544370480717646903284845510161 : Int) * (4847276095331323369 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (113892013793086895227181305598928926920247082366066252409 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F04AtanP2 * (q11EdgeS000G031082F04AtanDown ^ 2)) = N3.frac (113892013793086895227181305598928926920247082366066252409) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113892013793086895227181305598928926920247082366066252409 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (113892013793086895227181305598928926920247082366066252409 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F04AtanP2 * (q11EdgeS000G031082F04AtanDown ^ 2)) = q11EdgeS000G031082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F04AtanDown ^ 2) 2 q11EdgeS000G031082F04AtanP2 q11EdgeS000G031082F04AtanP3 q11EdgeS000G031082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6745ef0c331f01f7 : q11EdgeS000G031082F04AtanP4 = N3.frac (552066035908375469204605555896997575609371348705300042130327424880354245921) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G031082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F04AtanP4_exact : (q11EdgeS000G031082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G031082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G031082F04AtanP4 = N3.frac (552066035908375469204605555896997575609371348705300042130327424880354245921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6745ef0c331f01f7
  have hBridge2 : q11EdgeS000G031082F04AtanP3 = N3.frac (113892013793086895227181305598928926920247082366066252409) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b1da8f148a7ab89a
  have hBridge3 : q11EdgeS000G031082F04AtanDown = N3.frac (2201653037) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2201653037 : Int) * (2201653037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4847276095331323369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F04AtanDown ^ 2) = (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) := pow_two q11EdgeS000G031082F04AtanDown
  have hBridge10 : (q11EdgeS000G031082F04AtanDown ^ 2) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113892013793086895227181305598928926920247082366066252409 : Int) * (4847276095331323369 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (552066035908375469204605555896997575609371348705300042130327424880354245921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F04AtanP3 * (q11EdgeS000G031082F04AtanDown ^ 2)) = N3.frac (552066035908375469204605555896997575609371348705300042130327424880354245921) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (552066035908375469204605555896997575609371348705300042130327424880354245921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (552066035908375469204605555896997575609371348705300042130327424880354245921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F04AtanP3 * (q11EdgeS000G031082F04AtanDown ^ 2)) = q11EdgeS000G031082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F04AtanDown ^ 2) 3 q11EdgeS000G031082F04AtanP3 q11EdgeS000G031082F04AtanP4 q11EdgeS000G031082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9a401f07d01cca62 : q11EdgeS000G031082F04AtanP5 = N3.frac (2676016498902992401087531110777528293620171850292839237245942799259911390869067949167000227849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G031082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F04AtanP5_exact : (q11EdgeS000G031082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G031082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G031082F04AtanP5 = N3.frac (2676016498902992401087531110777528293620171850292839237245942799259911390869067949167000227849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9a401f07d01cca62
  have hBridge2 : q11EdgeS000G031082F04AtanP4 = N3.frac (552066035908375469204605555896997575609371348705300042130327424880354245921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6745ef0c331f01f7
  have hBridge3 : q11EdgeS000G031082F04AtanDown = N3.frac (2201653037) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2201653037 : Int) * (2201653037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4847276095331323369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F04AtanDown ^ 2) = (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) := pow_two q11EdgeS000G031082F04AtanDown
  have hBridge10 : (q11EdgeS000G031082F04AtanDown ^ 2) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (552066035908375469204605555896997575609371348705300042130327424880354245921 : Int) * (4847276095331323369 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (2676016498902992401087531110777528293620171850292839237245942799259911390869067949167000227849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F04AtanP4 * (q11EdgeS000G031082F04AtanDown ^ 2)) = N3.frac (2676016498902992401087531110777528293620171850292839237245942799259911390869067949167000227849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2676016498902992401087531110777528293620171850292839237245942799259911390869067949167000227849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (2676016498902992401087531110777528293620171850292839237245942799259911390869067949167000227849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F04AtanP4 * (q11EdgeS000G031082F04AtanDown ^ 2)) = q11EdgeS000G031082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F04AtanDown ^ 2) 4 q11EdgeS000G031082F04AtanP4 q11EdgeS000G031082F04AtanP5 q11EdgeS000G031082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e9cb968fa5ecfedc : q11EdgeS000G031082F04AtanP6 = N3.frac (12971390805844695591674365802350429832366322903451454928178279299249668226609918893592090798119942228769698303281) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G031082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F04AtanP6_exact : (q11EdgeS000G031082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G031082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G031082F04AtanP6 = N3.frac (12971390805844695591674365802350429832366322903451454928178279299249668226609918893592090798119942228769698303281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e9cb968fa5ecfedc
  have hBridge2 : q11EdgeS000G031082F04AtanP5 = N3.frac (2676016498902992401087531110777528293620171850292839237245942799259911390869067949167000227849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9a401f07d01cca62
  have hBridge3 : q11EdgeS000G031082F04AtanDown = N3.frac (2201653037) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2201653037 : Int) * (2201653037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4847276095331323369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F04AtanDown ^ 2) = (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanDown) := pow_two q11EdgeS000G031082F04AtanDown
  have hBridge10 : (q11EdgeS000G031082F04AtanDown ^ 2) = N3.frac (4847276095331323369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2676016498902992401087531110777528293620171850292839237245942799259911390869067949167000227849 : Int) * (4847276095331323369 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (12971390805844695591674365802350429832366322903451454928178279299249668226609918893592090798119942228769698303281 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F04AtanP5 * (q11EdgeS000G031082F04AtanDown ^ 2)) = N3.frac (12971390805844695591674365802350429832366322903451454928178279299249668226609918893592090798119942228769698303281) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12971390805844695591674365802350429832366322903451454928178279299249668226609918893592090798119942228769698303281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (12971390805844695591674365802350429832366322903451454928178279299249668226609918893592090798119942228769698303281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F04AtanP5 * (q11EdgeS000G031082F04AtanDown ^ 2)) = q11EdgeS000G031082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F04AtanDown ^ 2) 5 q11EdgeS000G031082F04AtanP5 q11EdgeS000G031082F04AtanP6 q11EdgeS000G031082F04AtanP5_exact hBridge19
def q11EdgeS000G031082F04AtanSeries : QI := ⟨((18452882053336726034434379159389224722294082774023945145282655739568167532617643561090157744603263762457061572026931627855848226212623158164834815918843 : Rat) / (45045 * 2 ^ 494)), ((18452882055432114855931698549926477936865083486291499880871706689477549916193940878124326041428812054180612054467639042027557024024661838444995186179333 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G031082F04AtanShifted : QI := ⟨((18452882053336726034434379159389224722294082774023945145282655739568167532617643561090157744603263762457061572026931627855848226212623158164834815918843 : Rat) / (45045 * 2 ^ 494)), ((18452882055432114855931698549926477936865083486291499880871706689477549916193940878124326041428812054180612054467639042027557024024661838444995186179333 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G031082F04AtanPositive : QI := ⟨((68674309650974665268942730895119515055815864442645493026525388371527078255179704520072371545537540180504086342004717005912223012763185082796382316312394180725469946063 : Rat) / (859165191650390625 * 2 ^ 494)), ((68674309651014631639201383415495301109475263205543079706620492489401655819109339009689015482556673127619356163118156517658777928814990159553748145154979982103492353841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G031082F04AtanValue : QI := ⟨((859151201173 : Rat) / 549755813888), ((429575600587 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ab5099c9837c54c9 : q11EdgeS000G031082F04AtanSeries.lo = N3.frac (18452882053336726034434379159389224722294082774023945145282655739568167532617643561090157744603263762457061572026931627855848226212623158164834815918843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G031082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18ad1c2fd4e5718c : q11EdgeS000G031082F04AtanSeries.hi = N3.frac (18452882055432114855931698549926477936865083486291499880871706689477549916193940878124326041428812054180612054467639042027557024024661838444995186179333) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G031082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F04AtanSeries_exact : atser q11EdgeS000G031082F04AtanRatio = q11EdgeS000G031082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G031082F04AtanRatio q11EdgeS000G031082F04AtanDown q11EdgeS000G031082F04AtanUp q11EdgeS000G031082F04AtanH0 q11EdgeS000G031082F04AtanP6 q11EdgeS000G031082F04AtanSeries
    q11EdgeS000G031082F04AtanDown_exact q11EdgeS000G031082F04AtanUp_exact q11EdgeS000G031082F04AtanH0_exact q11EdgeS000G031082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F04AtanDown = N3.frac (2201653037) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G031082F04AtanUp = N3.frac (8806612149) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G031082F04AtanH0 = N3.frac (8532814501009424466086775708778363510200684898805995391843302938616660104011813910083087423971978452608427591267337453) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b0f73073f19657c2
  have hBridge7 : q11EdgeS000G031082F04AtanP6 = N3.frac (12971390805844695591674365802350429832366322903451454928178279299249668226609918893592090798119942228769698303281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e9cb968fa5ecfedc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (2201653037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2201653037 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G031082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2201653037 : Int) * (8532814501009424466086775708778363510200684898805995391843302938616660104011813910083087423971978452608427591267337453 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (18786296960305038941382053244769711582123318386936257428259812942916394296794345979013274349324412963083905178108328182301294761 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanH0) = N3.frac (18786296960305038941382053244769711582123318386936257428259812942916394296794345979013274349324412963083905178108328182301294761) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2201653037 : Int) * (12971390805844695591674365802350429832366322903451454928178279299249668226609918893592090798119942228769698303281 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (28558501961801851399750379383793765578684715716906553524692325496627263872358132146400706544860524698235355042992360714397 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanP6) = N3.frac (28558501961801851399750379383793765578684715716906553524692325496627263872358132146400706544860524698235355042992360714397) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (28558501961801851399750379383793765578684715716906553524692325496627263872358132146400706544860524698235355042992360714397 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (28558501961801851399750379383793765578684715716906553524692325496627263872358132146400706544860524698235355042992360714397 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanP6) / (13 : Rat)) = N3.frac (28558501961801851399750379383793765578684715716906553524692325496627263872358132146400706544860524698235355042992360714397) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((18786296960305038941382053244769711582123318386936257428259812942916394296794345979013274349324412963083905178108328182301294761 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (28558501961801851399750379383793765578684715716906553524692325496627263872358132146400706544860524698235355042992360714397 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (18452882053336726034434379159389224722294082774023945145282655739568167532617643561090157744603263762457061572026931627855848226212623158164834815918843 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanH0) - ((q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanP6) / (13 : Rat))) = N3.frac (18452882053336726034434379159389224722294082774023945145282655739568167532617643561090157744603263762457061572026931627855848226212623158164834815918843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((18786296960305038941382053244769711582123318386936257428259812942916394296794345979013274349324412963083905178108328182301294761 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (28558501961801851399750379383793765578684715716906553524692325496627263872358132146400706544860524698235355042992360714397 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (18452882053336726034434379357299643317580912974294074274973451199853247450780059487207973436230202397898917346583827983739284384983633606101894566690053 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanH0) + ((q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanP6) / (13 : Rat))) = N3.frac (18452882053336726034434379357299643317580912974294074274973451199853247450780059487207973436230202397898917346583827983739284384983633606101894566690053) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8806612149 : Int) * 274877906944 - (2201653037 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G031082F04AtanUp - q11EdgeS000G031082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((18452882053336726034434379357299643317580912974294074274973451199853247450780059487207973436230202397898917346583827983739284384983633606101894566690053 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (18452882055432114855931698549926477936865083486291499880871706689477549916193940878124326041428812054180612054467639042027557024024661838444995186179333 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanH0) + ((q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G031082F04AtanUp - q11EdgeS000G031082F04AtanDown)) = N3.frac (18452882055432114855931698549926477936865083486291499880871706689477549916193940878124326041428812054180612054467639042027557024024661838444995186179333) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G031082F04AtanSeries.lo = N3.frac (18452882053336726034434379159389224722294082774023945145282655739568167532617643561090157744603263762457061572026931627855848226212623158164834815918843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ab5099c9837c54c9
  have hBridge52 : q11EdgeS000G031082F04AtanSeries.hi = N3.frac (18452882055432114855931698549926477936865083486291499880871706689477549916193940878124326041428812054180612054467639042027557024024661838444995186179333) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_18ad1c2fd4e5718c
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (18452882053336726034434379159389224722294082774023945145282655739568167532617643561090157744603263762457061572026931627855848226212623158164834815918843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (18452882053336726034434379159389224722294082774023945145282655739568167532617643561090157744603263762457061572026931627855848226212623158164834815918843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanH0) - ((q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanP6) / (13 : Rat))) = q11EdgeS000G031082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (18452882055432114855931698549926477936865083486291499880871706689477549916193940878124326041428812054180612054467639042027557024024661838444995186179333 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (18452882055432114855931698549926477936865083486291499880871706689477549916193940878124326041428812054180612054467639042027557024024661838444995186179333 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanH0) + ((q11EdgeS000G031082F04AtanDown * q11EdgeS000G031082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G031082F04AtanUp - q11EdgeS000G031082F04AtanDown)) = q11EdgeS000G031082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_45bb8f2631a96e68 : q11EdgeS000G031082F04AtanShifted.lo = N3.frac (18452882053336726034434379159389224722294082774023945145282655739568167532617643561090157744603263762457061572026931627855848226212623158164834815918843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G031082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca4fc1667fff4f7e : q11EdgeS000G031082F04AtanShifted.hi = N3.frac (18452882055432114855931698549926477936865083486291499880871706689477549916193940878124326041428812054180612054467639042027557024024661838444995186179333) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G031082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F04AtanShifted_exact : atanS q11EdgeS000G031082F04AtanReduced = q11EdgeS000G031082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G031082F04AtanReduced q11EdgeS000G031082F04AtanRatio q11EdgeS000G031082F04AtanIndex q11EdgeS000G031082F04AtanSeries q11EdgeS000G031082F04AtanShifted
    q11EdgeS000G031082F04AtanIndex_exact q11EdgeS000G031082F04AtanRatio_exact q11EdgeS000G031082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F04AtanSeries.lo = N3.frac (18452882053336726034434379159389224722294082774023945145282655739568167532617643561090157744603263762457061572026931627855848226212623158164834815918843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ab5099c9837c54c9
  have hBridge5 : q11EdgeS000G031082F04AtanSeries.hi = N3.frac (18452882055432114855931698549926477936865083486291499880871706689477549916193940878124326041428812054180612054467639042027557024024661838444995186179333) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_18ad1c2fd4e5718c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (18452882053336726034434379159389224722294082774023945145282655739568167532617643561090157744603263762457061572026931627855848226212623158164834815918843 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (18452882053336726034434379159389224722294082774023945145282655739568167532617643561090157744603263762457061572026931627855848226212623158164834815918843 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G031082F04AtanSeries.lo) = N3.frac (18452882053336726034434379159389224722294082774023945145282655739568167532617643561090157744603263762457061572026931627855848226212623158164834815918843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (18452882055432114855931698549926477936865083486291499880871706689477549916193940878124326041428812054180612054467639042027557024024661838444995186179333 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (18452882055432114855931698549926477936865083486291499880871706689477549916193940878124326041428812054180612054467639042027557024024661838444995186179333 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G031082F04AtanSeries.hi) = N3.frac (18452882055432114855931698549926477936865083486291499880871706689477549916193940878124326041428812054180612054467639042027557024024661838444995186179333) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G031082F04AtanShifted.lo = N3.frac (18452882053336726034434379159389224722294082774023945145282655739568167532617643561090157744603263762457061572026931627855848226212623158164834815918843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_45bb8f2631a96e68
  have hBridge17 : q11EdgeS000G031082F04AtanShifted.hi = N3.frac (18452882055432114855931698549926477936865083486291499880871706689477549916193940878124326041428812054180612054467639042027557024024661838444995186179333) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ca4fc1667fff4f7e
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (18452882053336726034434379159389224722294082774023945145282655739568167532617643561090157744603263762457061572026931627855848226212623158164834815918843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (18452882053336726034434379159389224722294082774023945145282655739568167532617643561090157744603263762457061572026931627855848226212623158164834815918843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G031082F04AtanSeries.lo) = q11EdgeS000G031082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (18452882055432114855931698549926477936865083486291499880871706689477549916193940878124326041428812054180612054467639042027557024024661838444995186179333 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (18452882055432114855931698549926477936865083486291499880871706689477549916193940878124326041428812054180612054467639042027557024024661838444995186179333 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G031082F04AtanSeries.hi) = q11EdgeS000G031082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G031082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f868540b4152cecd : q11EdgeS000G031082F04AtanPositive.lo = N3.frac (68674309650974665268942730895119515055815864442645493026525388371527078255179704520072371545537540180504086342004717005912223012763185082796382316312394180725469946063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G031082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e6adfd021c2615c : q11EdgeS000G031082F04AtanPositive.hi = N3.frac (68674309651014631639201383415495301109475263205543079706620492489401655819109339009689015482556673127619356163118156517658777928814990159553748145154979982103492353841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G031082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F04AtanPositive_exact : atanP q11EdgeS000G031082F04AtanMagnitude = q11EdgeS000G031082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G031082F04AtanMagnitude q11EdgeS000G031082F04AtanReduced q11EdgeS000G031082F04AtanShifted q11EdgeS000G031082F04AtanPositive
    q11EdgeS000G031082F04AtanReduced_exact q11EdgeS000G031082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F04AtanMagnitude = N3.frac (34544700162032700691549) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (1 : Int) * 276688093550000000000 < (34544700162032700691549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34268012068482700691548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G031082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G031082F04AtanShifted.lo = N3.frac (18452882053336726034434379159389224722294082774023945145282655739568167532617643561090157744603263762457061572026931627855848226212623158164834815918843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_45bb8f2631a96e68
  have hBridge24 : q11EdgeS000G031082F04AtanShifted.hi = N3.frac (18452882055432114855931698549926477936865083486291499880871706689477549916193940878124326041428812054180612054467639042027557024024661838444995186179333) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ca4fc1667fff4f7e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (18452882055432114855931698549926477936865083486291499880871706689477549916193940878124326041428812054180612054467639042027557024024661838444995186179333 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68674309650974665268942730895119515055815864442645493026525388371527078255179704520072371545537540180504086342004717005912223012763185082796382316312394180725469946063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082F04AtanShifted.hi) = N3.frac (68674309650974665268942730895119515055815864442645493026525388371527078255179704520072371545537540180504086342004717005912223012763185082796382316312394180725469946063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (18452882053336726034434379159389224722294082774023945145282655739568167532617643561090157744603263762457061572026931627855848226212623158164834815918843 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68674309651014631639201383415495301109475263205543079706620492489401655819109339009689015482556673127619356163118156517658777928814990159553748145154979982103492353841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082F04AtanShifted.lo) = N3.frac (68674309651014631639201383415495301109475263205543079706620492489401655819109339009689015482556673127619356163118156517658777928814990159553748145154979982103492353841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G031082F04AtanPositive.lo = N3.frac (68674309650974665268942730895119515055815864442645493026525388371527078255179704520072371545537540180504086342004717005912223012763185082796382316312394180725469946063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f868540b4152cecd
  have hBridge46 : q11EdgeS000G031082F04AtanPositive.hi = N3.frac (68674309651014631639201383415495301109475263205543079706620492489401655819109339009689015482556673127619356163118156517658777928814990159553748145154979982103492353841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6e6adfd021c2615c
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68674309650974665268942730895119515055815864442645493026525388371527078255179704520072371545537540180504086342004717005912223012763185082796382316312394180725469946063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68674309650974665268942730895119515055815864442645493026525388371527078255179704520072371545537540180504086342004717005912223012763185082796382316312394180725469946063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082F04AtanShifted.hi) = q11EdgeS000G031082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68674309651014631639201383415495301109475263205543079706620492489401655819109339009689015482556673127619356163118156517658777928814990159553748145154979982103492353841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68674309651014631639201383415495301109475263205543079706620492489401655819109339009689015482556673127619356163118156517658777928814990159553748145154979982103492353841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082F04AtanShifted.lo) = q11EdgeS000G031082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G031082F04AtanValue_exact : atanI q11EdgeS000G031082F04AtanArgument = q11EdgeS000G031082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G031082F04AtanArgument q11EdgeS000G031082F04AtanMagnitude q11EdgeS000G031082F04AtanPositive q11EdgeS000G031082F04AtanValue
    q11EdgeS000G031082F04AtanMagnitude_exact q11EdgeS000G031082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F04AtanArgument = N3.frac (34544700162032700691549) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (0 : Int) * 276688093550000000000 ≤ (34544700162032700691549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34544700162032700691549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G031082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082F04AtanPositive.lo = N3.frac (68674309650974665268942730895119515055815864442645493026525388371527078255179704520072371545537540180504086342004717005912223012763185082796382316312394180725469946063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f868540b4152cecd
  have hBridge10 : q11EdgeS000G031082F04AtanPositive.hi = N3.frac (68674309651014631639201383415495301109475263205543079706620492489401655819109339009689015482556673127619356163118156517658777928814990159553748145154979982103492353841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6e6adfd021c2615c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1718302402346 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68674309650974665268942730895119515055815864442645493026525388371527078255179704520072371545537540180504086342004717005912223012763185082796382316312394180725469946063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25652215684930583813927287511623875600003675553485365925189448888076331766171669652659038683511279247633084773839910436052970128472908059186236435611384978296052645888 rfl
  have hInt13 : (68674309650974665268942730895119515055815864442645493026525388371527078255179704520072371545537540180504086342004717005912223012763185082796382316312394180725469946063 : Int) * 1099511627776 < ((1718302402346 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18291272892876875580630227243386491975760575489122017040576402751400190101058437334315707695393406952646416511273764979048734266675073444445588869988615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G031082F04AtanPositive.lo) = N3.frac (1718302402346) 1099511627776 := root129_rdn_cert (1718302402346 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1718302402348 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68674309651014631639201383415495301109475263205543079706620492489401655819109339009689015482556673127619356163118156517658777928814990159553748145154979982103492353841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25652215926512471246115303831178323299245629524301690091900951973240930702048708079792384243469037565239793799295503529246496821876852824185335672106226466087675887615 rfl
  have hInt17 : (68674309651014631639201383415495301109475263205543079706620492489401655819109339009689015482556673127619356163118156517658777928814990159553748145154979982103492353841 : Int) * 1099511627776 ≤ (1718302402348 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18291272651294988148442210923832044276518621518305692873864899666235591165181398907182362135435648635039707485818171885855207573271128679446489633493773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G031082F04AtanPositive.hi) = N3.frac (1718302402348) 1099511627776 := root129_rup_cert (1718302402348 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G031082F04AtanValue.lo = N3.frac (859151201173) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G031082F04AtanValue.hi = N3.frac (429575600587) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1718302402346 : Int) * 549755813888 = (859151201173 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G031082F04AtanPositive.lo) = q11EdgeS000G031082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1718302402348 : Int) * 274877906944 = (429575600587 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G031082F04AtanPositive.hi) = q11EdgeS000G031082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G031082F04 : EV := ⟨⟨((7172808402385 : Rat) / 1099511627776), ((7172808402611 : Rat) / 1099511627776)⟩, ⟨((2124547322477 : Rat) / 1099511627776), ((4249094645019 : Rat) / 2199023255552)⟩, ⟨((859151201173 : Rat) / 549755813888), ((429575600587 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G031082F04AtU_exact : edge q11EdgeS000G031082F04U q11EdgeS000G031082Y = q11EdgeS000G031082F04 := by
  refine q11Edge082_exact q11EdgeS000G031082F04U q11EdgeS000G031082Y q11EdgeS000G031082F04LogArgument q11EdgeS000G031082F04AtanArgument q11EdgeS000G031082F04LogValue q11EdgeS000G031082F04AtanValue q11EdgeS000G031082F04
    q11EdgeS000G031082F04LogArgument_exact q11EdgeS000G031082F04AtanArgument_exact q11EdgeS000G031082F04LogValue_exact q11EdgeS000G031082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F04U = N3.frac (34544700162032700691549) (5002919711718401005000) := rfl
  have hBridge5 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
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
  have hInt17 : 0 < (5002919711718401005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5002919711718401004999 rfl
  have hInt18 : (0 : Int) * 5002919711718401005000 ≤ (34544700162032700691549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34544700162032700691549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G031082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000583942343680201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000583942343680200 rfl
  have hInt22 : (0 : Int) * 1000583942343680201 ≤ (55337618710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55337618710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G031082F04LogValue.lo = N3.frac (2124547322477) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G031082F04LogValue.hi = N3.frac (4249094645019) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2124547322477 : Int) * (1099511627776 : Int) = (2124547322477 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F04LogValue.lo) = N3.frac (2124547322477) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4249094645019 : Int) * (2199023255552 : Int) = (4249094645019 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F04LogValue.hi) = N3.frac (4249094645019) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G031082F04AtanValue.lo = N3.frac (859151201173) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G031082F04AtanValue.hi = N3.frac (429575600587) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2124547322477 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1025035694701 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F04LogValue.lo) - (1 : Rat)) = N3.frac (1025035694701) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5500768395864135751139464314880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34544700162032700691549 : Int) * (1025035694701 : Int) * (5500768395864135751139464314880000 : Int) = (35409550728826936617641132334781849 : Int) * 5002919711718401005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F04LogValue.lo) - (1 : Rat))) = N3.frac (35409550728826936617641132334781849) (5500768395864135751139464314880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4297475309268856055577706496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (55337618710000000 : Int) * (859151201173 : Int) * (4297475309268856055577706496 : Int) = (371432668630859208959609375 : Int) * 1000583942343680201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G031082Y * q11EdgeS000G031082F04AtanValue.lo) = N3.frac (371432668630859208959609375) (4297475309268856055577706496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5500768395864135751139464314880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4297475309268856055577706496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5500768395864135751139464314880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((35409550728826936617641132334781849 : Int) * 4297475309268856055577706496 + (371432668630859208959609375 : Int) * 5500768395864135751139464314880000) * (5500768395864135751139464314880000 : Int) = (35884984544674436405109432334781849 : Int) * 5500768395864135751139464314880000 * 4297475309268856055577706496 := rfl
  have hBridge57 : ((q11EdgeS000G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F04AtanValue.lo)) = N3.frac (35884984544674436405109432334781849) (5500768395864135751139464314880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4249094645019 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050071389467 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F04LogValue.hi) - (1 : Rat)) = N3.frac (2050071389467) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34544700162032700691549 : Int) * (2050071389467 : Int) * (11001536791728271502278928629760000 : Int) = (70819101459899278745814390214514383 : Int) * 5002919711718401005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F04LogValue.hi) - (1 : Rat))) = N3.frac (70819101459899278745814390214514383) (11001536791728271502278928629760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148737654634428027788853248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (55337618710000000 : Int) * (429575600587 : Int) * (2148737654634428027788853248 : Int) = (185716334315645767052890625 : Int) * 1000583942343680201 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G031082Y * q11EdgeS000G031082F04AtanValue.hi) = N3.frac (185716334315645767052890625) (2148737654634428027788853248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148737654634428027788853248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((70819101459899278745814390214514383 : Int) * 2148737654634428027788853248 + (185716334315645767052890625 : Int) * 11001536791728271502278928629760000) * (11001536791728271502278928629760000 : Int) = (71769969091595385073125190214514383 : Int) * 11001536791728271502278928629760000 * 2148737654634428027788853248 := rfl
  have hBridge77 : ((q11EdgeS000G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F04AtanValue.hi)) = N3.frac (71769969091595385073125190214514383) (11001536791728271502278928629760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5500768395864135751139464314880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7172808402385 : Int) * 5500768395864135751139464314880000 ≤ (35884984544674436405109432334781849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3460965107842734088187592860237824 rfl
  have hInt80 : (35884984544674436405109432334781849 : Int) * 1099511627776 < ((7172808402385 : Int)+1) * 5500768395864135751139464314880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2039803288021401662951871454642175 rfl
  have hBridge81 : (rdn ((q11EdgeS000G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F04AtanValue.lo))) = N3.frac (7172808402385) 1099511627776 := root129_rdn_cert (7172808402385 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11001536791728271502278928629760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7172808402611 : Int)-1) * 11001536791728271502278928629760000 < (71769969091595385073125190214514383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1642507083703644699314166020702207 rfl
  have hInt84 : (71769969091595385073125190214514383 : Int) * 1099511627776 ≤ (7172808402611 : Int) * 11001536791728271502278928629760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9359029708024626802964762609057792 rfl
  have hBridge85 : (rup ((q11EdgeS000G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F04AtanValue.hi))) = N3.frac (7172808402611) 1099511627776 := root129_rup_cert (7172808402611 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G031082F04.g.lo = N3.frac (7172808402385) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7172808402385 : Int) * 1099511627776 = (7172808402385 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F04AtanValue.lo))) = q11EdgeS000G031082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G031082F04.g.hi = N3.frac (7172808402611) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7172808402611 : Int) * 1099511627776 = (7172808402611 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F04AtanValue.hi))) = q11EdgeS000G031082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G031082F04.l.lo = N3.frac (2124547322477) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2124547322477 : Int) * 1099511627776 = (2124547322477 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F04LogValue.lo) = q11EdgeS000G031082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G031082F04.l.hi = N3.frac (4249094645019) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4249094645019 : Int) * 2199023255552 = (4249094645019 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F04LogValue.hi) = q11EdgeS000G031082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G031082F04.a.lo = N3.frac (859151201173) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (859151201173 : Int) * 549755813888 = (859151201173 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G031082F04AtanValue.lo = q11EdgeS000G031082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G031082F04.a.hi = N3.frac (429575600587) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (429575600587 : Int) * 274877906944 = (429575600587 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G031082F04AtanValue.hi = q11EdgeS000G031082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G031082F04_exact : edge (q11EdgeS000G031082X + frequencyEdge 4) q11EdgeS000G031082Y = q11EdgeS000G031082F04 := by
  rw [q11EdgeS000G031082F04U_exact]
  exact q11EdgeS000G031082F04AtU_exact

end Li2Lean.P0.Q11Data
end
