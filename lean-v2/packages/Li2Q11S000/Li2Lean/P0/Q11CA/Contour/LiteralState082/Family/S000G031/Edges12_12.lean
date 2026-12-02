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
def q11EdgeS000G031082F03U : Rat := ((29541780450314299686549 : Rat) / 5002919711718401005000)
def q11EdgeS000G031082F03LogArgument : Rat := ((872793348475684480722770036627064799651529401 : Rat) / 25029205641900528618149519113985010025000000)
def q11EdgeS000G031082F03AtanArgument : Rat := ((29541780450314299686549 : Rat) / 276688093550000000000)
theorem q11EdgeS000G031082F03U_exact : q11EdgeS000G031082X + frequencyEdge 3 = q11EdgeS000G031082F03U := by
  have hBridge1 : q11EdgeS000G031082X = N3.frac (12031561459299896169049) (5002919711718401005000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031561459299896169049 : Int) * 2 + (7 : Int) * 5002919711718401005000) * (5002919711718401005000 : Int) = (29541780450314299686549 : Int) * 5002919711718401005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G031082X + frequencyEdge 3) = N3.frac (29541780450314299686549) (5002919711718401005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G031082F03U = N3.frac (29541780450314299686549) (5002919711718401005000) := rfl
  have hInt9 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29541780450314299686549 : Int) * 5002919711718401005000 = (29541780450314299686549 : Int) * 5002919711718401005000 := rfl
  have hBridge12 : (q11EdgeS000G031082X + frequencyEdge 3) = q11EdgeS000G031082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G031082F03LogArgument_exact : q11EdgeS000G031082F03U ^ 2 + q11EdgeS000G031082Y ^ 2 = q11EdgeS000G031082F03LogArgument := by
  have hBridge1 : q11EdgeS000G031082F03U = N3.frac (29541780450314299686549) (5002919711718401005000) := rfl
  have hInt2 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29541780450314299686549 : Int) * (29541780450314299686549 : Int) * (25029205641900528618149519113985010025000000 : Int) = (872716792174572147171167536627064799651529401 : Int) * 5002919711718401005000 * 5002919711718401005000 := rfl
  have hBridge6 : (q11EdgeS000G031082F03U * q11EdgeS000G031082F03U) = N3.frac (872716792174572147171167536627064799651529401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F03U ^ 2) = (q11EdgeS000G031082F03U * q11EdgeS000G031082F03U) := pow_two q11EdgeS000G031082F03U
  have hBridge8 : (q11EdgeS000G031082F03U ^ 2) = N3.frac (872716792174572147171167536627064799651529401) (25029205641900528618149519113985010025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((872716792174572147171167536627064799651529401 : Int) * 1001168225676021144725980764559400401 + (3062252044493342064100000000000000 : Int) * 25029205641900528618149519113985010025000000) * (25029205641900528618149519113985010025000000 : Int) = (872793348475684480722770036627064799651529401 : Int) * 25029205641900528618149519113985010025000000 * 1001168225676021144725980764559400401 := rfl
  have hBridge21 : ((q11EdgeS000G031082F03U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = N3.frac (872793348475684480722770036627064799651529401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G031082F03LogArgument = N3.frac (872793348475684480722770036627064799651529401) (25029205641900528618149519113985010025000000) := rfl
  have hInt23 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (872793348475684480722770036627064799651529401 : Int) * 25029205641900528618149519113985010025000000 = (872793348475684480722770036627064799651529401 : Int) * 25029205641900528618149519113985010025000000 := rfl
  have hBridge26 : ((q11EdgeS000G031082F03U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = q11EdgeS000G031082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G031082F03AtanArgument_exact : q11EdgeS000G031082F03U / q11EdgeS000G031082Y = q11EdgeS000G031082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G031082F03U = N3.frac (29541780450314299686549) (5002919711718401005000) := rfl
  have hBridge2 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55337618710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29541780450314299686549 : Int) * 1000583942343680201 * (276688093550000000000 : Int) = (29541780450314299686549 : Int) * 5002919711718401005000 * (55337618710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G031082F03U / q11EdgeS000G031082Y) = N3.frac (29541780450314299686549) (276688093550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G031082F03AtanArgument = N3.frac (29541780450314299686549) (276688093550000000000) := rfl
  have hInt10 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29541780450314299686549 : Int) * 276688093550000000000 = (29541780450314299686549 : Int) * 276688093550000000000 := rfl
  have hBridge13 : (q11EdgeS000G031082F03U / q11EdgeS000G031082Y) = q11EdgeS000G031082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G031082F03LogK : Int := 5
def q11EdgeS000G031082F03LogDown : Rat := ((1198158324799 : Rat) / 1099511627776)
def q11EdgeS000G031082F03LogUp : Rat := ((18721223825 : Rat) / 17179869184)
def q11EdgeS000G031082F03LogY : Rat := ((98646697023 : Rat) / 2297669952575)
theorem q11EdgeS000G031082F03LogK_exact : logRed q11EdgeS000G031082F03LogArgument = q11EdgeS000G031082F03LogK := by
  have hBridge1 : q11EdgeS000G031082F03LogArgument = N3.frac (872793348475684480722770036627064799651529401) (25029205641900528618149519113985010025000000) := rfl
  have hInt2 : (25029205641900528618149519113985010025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9518456288240804027818184045604145671169399 : Int) * 872793348475684480722770036627064799651529401 + (331918058247345421779267900756078466704901700 : Int) * 25029205641900528618149519113985010025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G031082F03LogArgument.num = (872793348475684480722770036627064799651529401 : Int) ∧ q11EdgeS000G031082F03LogArgument.den = (25029205641900528618149519113985010025000000 : Nat) := N3.canonical hInt2 (-9518456288240804027818184045604145671169399) (331918058247345421779267900756078466704901700) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 872793348475684480722770036627064799651529401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (872793348475684480722770036627064799651529401 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 872793348475684480722770036627064799651529401 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (872793348475684480722770036627064799651529401 : Int) * 1 * (800934580540816915780784611647520320800000000 : Int) = (872793348475684480722770036627064799651529401 : Int) * 25029205641900528618149519113985010025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G031082F03LogArgument / pow2z (5 : Int)) = N3.frac (872793348475684480722770036627064799651529401) (800934580540816915780784611647520320800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (800934580540816915780784611647520320800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800934580540816915780784611647520320799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (872793348475684480722770036627064799651529401 : Int) * 3 ≤ (4 : Int) * 800934580540816915780784611647520320800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585358276736214220954828336708886884245411797 rfl
  have hBridge42 : (q11EdgeS000G031082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (800934580540816915780784611647520320800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800934580540816915780784611647520320799999999 rfl
  have hInt45 : (2 : Int) * 800934580540816915780784611647520320800000000 ≤ (872793348475684480722770036627064799651529401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016510884345419610606740886586153757354588203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G031082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G031082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G031082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 872793348475684480722770036627064799651529401 : Int) - (Nat.log2 25029205641900528618149519113985010025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G031082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G031082F03LogDown_exact : rdn (q11EdgeS000G031082F03LogArgument / pow2z q11EdgeS000G031082F03LogK) = q11EdgeS000G031082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G031082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G031082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F03LogArgument = N3.frac (872793348475684480722770036627064799651529401) (25029205641900528618149519113985010025000000) := rfl
  have hInt10 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800934580540816915780784611647520320800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872793348475684480722770036627064799651529401 : Int) * 1 * (800934580540816915780784611647520320800000000 : Int) = (872793348475684480722770036627064799651529401 : Int) * 25029205641900528618149519113985010025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F03LogArgument / pow2z q11EdgeS000G031082F03LogK) = N3.frac (872793348475684480722770036627064799651529401) (800934580540816915780784611647520320800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800934580540816915780784611647520320800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198158324799 : Int) * 800934580540816915780784611647520320800000000 ≤ (872793348475684480722770036627064799651529401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190512500407418554112427489845333742232242176 rfl
  have hInt18 : (872793348475684480722770036627064799651529401 : Int) * 1099511627776 < ((1198158324799 : Int)+1) * 800934580540816915780784611647520320800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 610422080133398361668357121802186578567757823 rfl
  have hBridge19 : (rdn (q11EdgeS000G031082F03LogArgument / pow2z q11EdgeS000G031082F03LogK)) = N3.frac (1198158324799) 1099511627776 := root129_rdn_cert (1198158324799 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082F03LogDown = N3.frac (1198158324799) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198158324799 : Int) * 1099511627776 = (1198158324799 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G031082F03LogArgument / pow2z q11EdgeS000G031082F03LogK)) = q11EdgeS000G031082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082F03LogUp_exact : rup (q11EdgeS000G031082F03LogArgument / pow2z q11EdgeS000G031082F03LogK) = q11EdgeS000G031082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G031082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G031082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F03LogArgument = N3.frac (872793348475684480722770036627064799651529401) (25029205641900528618149519113985010025000000) := rfl
  have hInt10 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800934580540816915780784611647520320800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872793348475684480722770036627064799651529401 : Int) * 1 * (800934580540816915780784611647520320800000000 : Int) = (872793348475684480722770036627064799651529401 : Int) * 25029205641900528618149519113985010025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F03LogArgument / pow2z q11EdgeS000G031082F03LogK) = N3.frac (872793348475684480722770036627064799651529401) (800934580540816915780784611647520320800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800934580540816915780784611647520320800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198158324800 : Int)-1) * 800934580540816915780784611647520320800000000 < (872793348475684480722770036627064799651529401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190512500407418554112427489845333742232242175 rfl
  have hInt18 : (872793348475684480722770036627064799651529401 : Int) * 1099511627776 ≤ (1198158324800 : Int) * 800934580540816915780784611647520320800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 610422080133398361668357121802186578567757824 rfl
  have hBridge19 : (rup (q11EdgeS000G031082F03LogArgument / pow2z q11EdgeS000G031082F03LogK)) = N3.frac (1198158324800) 1099511627776 := root129_rup_cert (1198158324800 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082F03LogUp = N3.frac (18721223825) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198158324800 : Int) * 17179869184 = (18721223825 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G031082F03LogArgument / pow2z q11EdgeS000G031082F03LogK)) = q11EdgeS000G031082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082F03LogY_exact : logCoordinate q11EdgeS000G031082F03LogDown = q11EdgeS000G031082F03LogY := by
  have hBridge1 : q11EdgeS000G031082F03LogDown = N3.frac (1198158324799) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1198158324799 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (98646697023 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G031082F03LogDown - (1 : Rat)) = N3.frac (98646697023) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1198158324799 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2297669952575 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G031082F03LogDown + (1 : Rat)) = N3.frac (2297669952575) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98646697023 : Int) * 1099511627776 * (2297669952575 : Int) = (98646697023 : Int) * 1099511627776 * (2297669952575 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G031082F03LogDown - (1 : Rat)) / (q11EdgeS000G031082F03LogDown + (1 : Rat))) = N3.frac (98646697023) (2297669952575) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G031082F03LogDown = ((q11EdgeS000G031082F03LogDown - (1 : Rat)) / (q11EdgeS000G031082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G031082F03LogDown = N3.frac (98646697023) (2297669952575) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G031082F03LogY = N3.frac (98646697023) (2297669952575) := rfl
  have hInt23 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98646697023 : Int) * 2297669952575 = (98646697023 : Int) * 2297669952575 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G031082F03LogDown = q11EdgeS000G031082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G031082F03LogH0 : Rat := ((45137363526515687285821541117786873082253895658504334968058667259166383290488289634517449935983141751351790329865038281755524 : Rat) / 45109616377442244410856304612082676369542116593752032705947633915061177700012645807875613288319808818301186803722381591796875)
def q11EdgeS000G031082F03LogH1 : Rat := ((8554103986476050064869628046828821374640312325849134448343002219850649521527841008606148988283316843 : Rat) / 25633924377371446667896204796396985571021042189672245618468616984510245434981834758175249176025390625)
def q11EdgeS000G031082F03LogH2 : Rat := ((324131169622915335744916809583425214168779117160985444711828438582654431264 : Rat) / 1618521803734242949822437304604207393916720970396647974917948141069091796875)
def q11EdgeS000G031082F03LogH3 : Rat := ((307019800964489922509932602585704310319845904760887 : Rat) / 2146057256101928093351616086970412741877885092578125)
def q11EdgeS000G031082F03LogH4 : Rat := ((58159739858127958253999636 : Rat) / 522649433885634272163931875)
def q11EdgeS000G031082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082F03LogP1 : Rat := ((9731170833547557062529 : Rat) / 5279287210966002749130625)
def q11EdgeS000G031082F03LogP2 : Rat := ((94695685791686656521870542770039387215875841 : Rat) / 27870873455869196017553455674940425219193312890625)
def q11EdgeS000G031082F03LogP3 : Rat := ((921499895638844997367180959859207125579901684102101724091937461889 : Rat) / 147138345794022086347494300418564308537883724581513452265268012824462890625)
def q11EdgeS000G031082F03LogP4 : Rat := ((8967272907557846116164259172639580512158993594439468673310042158553213590101312727457281 : Rat) / 776785587193074141451400145345363199121849763323401382377836878318492285908540447217431793212890625)
def q11EdgeS000G031082F03LogP5 : Rat := ((87262064574488110998078227880356110558704772917319760438112090434370556994027660034372968189238382947693323649 : Rat) / 4100874216131113128259664055643879669958374235795639336904330355914652518182967800715964844392709892572835163974761962890625)
def q11EdgeS000G031082F03LogP6 : Rat := ((849162057662402221398387992573590609544508882430890319779443277832903707270929662368465367211750090256779964878554890170591327448321 : Rat) / 21649692803001216987705886128668413972337661678902926934329586677807898553038465244847492911469829929939480574193864774323783607473433017730712890625)
theorem q11EdgeS000G031082F03LogH6_exact : hsum (q11EdgeS000G031082F03LogY ^ 2) 6 0 = q11EdgeS000G031082F03LogH6 := by
  have hBridge1 : q11EdgeS000G031082F03LogY = N3.frac (98646697023) (2297669952575) := rfl
  have hInt2 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98646697023 : Int) * (98646697023 : Int) * (5279287210966002749130625 : Int) = (9731170833547557062529 : Int) * 2297669952575 * 2297669952575 := rfl
  have hBridge6 : (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) = N3.frac (9731170833547557062529) (5279287210966002749130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F03LogY ^ 2) = (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) := pow_two q11EdgeS000G031082F03LogY
  have hBridge8 : (q11EdgeS000G031082F03LogY ^ 2) = N3.frac (9731170833547557062529) (5279287210966002749130625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G031082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G031082F03LogH5_exact : hsum (q11EdgeS000G031082F03LogY ^ 2) 5 1 = q11EdgeS000G031082F03LogH5 := by
  have hBridge1 : q11EdgeS000G031082F03LogY = N3.frac (98646697023) (2297669952575) := rfl
  have hInt2 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98646697023 : Int) * (98646697023 : Int) * (5279287210966002749130625 : Int) = (9731170833547557062529 : Int) * 2297669952575 * 2297669952575 := rfl
  have hBridge6 : (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) = N3.frac (9731170833547557062529) (5279287210966002749130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F03LogY ^ 2) = (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) := pow_two q11EdgeS000G031082F03LogY
  have hBridge8 : (q11EdgeS000G031082F03LogY ^ 2) = N3.frac (9731170833547557062529) (5279287210966002749130625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9731170833547557062529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5279287210966002749130625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G031082F03LogY ^ 2) * q11EdgeS000G031082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082F03LogY ^ 2) * q11EdgeS000G031082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082F03LogY ^ 2) * q11EdgeS000G031082F03LogH6)) = q11EdgeS000G031082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F03LogY ^ 2) 5 0 q11EdgeS000G031082F03LogH6 q11EdgeS000G031082F03LogH5 q11EdgeS000G031082F03LogH6_exact hBridge32
theorem q11EdgeS000G031082F03LogH4_exact : hsum (q11EdgeS000G031082F03LogY ^ 2) 4 2 = q11EdgeS000G031082F03LogH4 := by
  have hBridge1 : q11EdgeS000G031082F03LogY = N3.frac (98646697023) (2297669952575) := rfl
  have hInt2 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98646697023 : Int) * (98646697023 : Int) * (5279287210966002749130625 : Int) = (9731170833547557062529 : Int) * 2297669952575 * 2297669952575 := rfl
  have hBridge6 : (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) = N3.frac (9731170833547557062529) (5279287210966002749130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F03LogY ^ 2) = (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) := pow_two q11EdgeS000G031082F03LogY
  have hBridge8 : (q11EdgeS000G031082F03LogY ^ 2) = N3.frac (9731170833547557062529) (5279287210966002749130625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F03LogH4 = N3.frac (58159739858127958253999636) (522649433885634272163931875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58072159320626030240436875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9731170833547557062529 : Int) * (1 : Int) * (58072159320626030240436875 : Int) = (9731170833547557062529 : Int) * 5279287210966002749130625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G031082F03LogY ^ 2) * q11EdgeS000G031082F03LogH5) = N3.frac (9731170833547557062529) (58072159320626030240436875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58072159320626030240436875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (522649433885634272163931875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58072159320626030240436875 + (9731170833547557062529 : Int) * 9) * (522649433885634272163931875 : Int) = (58159739858127958253999636 : Int) * 9 * 58072159320626030240436875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082F03LogY ^ 2) * q11EdgeS000G031082F03LogH5)) = N3.frac (58159739858127958253999636) (522649433885634272163931875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522649433885634272163931875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (522649433885634272163931875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58159739858127958253999636 : Int) * 522649433885634272163931875 = (58159739858127958253999636 : Int) * 522649433885634272163931875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082F03LogY ^ 2) * q11EdgeS000G031082F03LogH5)) = q11EdgeS000G031082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F03LogY ^ 2) 4 1 q11EdgeS000G031082F03LogH5 q11EdgeS000G031082F03LogH4 q11EdgeS000G031082F03LogH5_exact hBridge32
theorem q11EdgeS000G031082F03LogH3_exact : hsum (q11EdgeS000G031082F03LogY ^ 2) 3 3 = q11EdgeS000G031082F03LogH3 := by
  have hBridge1 : q11EdgeS000G031082F03LogY = N3.frac (98646697023) (2297669952575) := rfl
  have hInt2 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98646697023 : Int) * (98646697023 : Int) * (5279287210966002749130625 : Int) = (9731170833547557062529 : Int) * 2297669952575 * 2297669952575 := rfl
  have hBridge6 : (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) = N3.frac (9731170833547557062529) (5279287210966002749130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F03LogY ^ 2) = (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) := pow_two q11EdgeS000G031082F03LogY
  have hBridge8 : (q11EdgeS000G031082F03LogY ^ 2) = N3.frac (9731170833547557062529) (5279287210966002749130625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F03LogH3 = N3.frac (307019800964489922509932602585704310319845904760887) (2146057256101928093351616086970412741877885092578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F03LogH4 = N3.frac (58159739858127958253999636) (522649433885634272163931875) := rfl
  have hInt19 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522649433885634272163931875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (306579608014561156193088012424344677411126441796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9731170833547557062529 : Int) * (58159739858127958253999636 : Int) * (306579608014561156193088012424344677411126441796875 : Int) = (62884707132680902406370023051376129817066137716 : Int) * 5279287210966002749130625 * 522649433885634272163931875 := rfl
  have hBridge23 : ((q11EdgeS000G031082F03LogY ^ 2) * q11EdgeS000G031082F03LogH4) = N3.frac (62884707132680902406370023051376129817066137716) (306579608014561156193088012424344677411126441796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (306579608014561156193088012424344677411126441796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2146057256101928093351616086970412741877885092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 306579608014561156193088012424344677411126441796875 + (62884707132680902406370023051376129817066137716 : Int) * 7) * (2146057256101928093351616086970412741877885092578125 : Int) = (307019800964489922509932602585704310319845904760887 : Int) * 7 * 306579608014561156193088012424344677411126441796875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082F03LogY ^ 2) * q11EdgeS000G031082F03LogH4)) = N3.frac (307019800964489922509932602585704310319845904760887) (2146057256101928093351616086970412741877885092578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2146057256101928093351616086970412741877885092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2146057256101928093351616086970412741877885092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (307019800964489922509932602585704310319845904760887 : Int) * 2146057256101928093351616086970412741877885092578125 = (307019800964489922509932602585704310319845904760887 : Int) * 2146057256101928093351616086970412741877885092578125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082F03LogY ^ 2) * q11EdgeS000G031082F03LogH4)) = q11EdgeS000G031082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F03LogY ^ 2) 3 2 q11EdgeS000G031082F03LogH4 q11EdgeS000G031082F03LogH3 q11EdgeS000G031082F03LogH4_exact hBridge32
theorem q11EdgeS000G031082F03LogH2_exact : hsum (q11EdgeS000G031082F03LogY ^ 2) 2 4 = q11EdgeS000G031082F03LogH2 := by
  have hBridge1 : q11EdgeS000G031082F03LogY = N3.frac (98646697023) (2297669952575) := rfl
  have hInt2 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98646697023 : Int) * (98646697023 : Int) * (5279287210966002749130625 : Int) = (9731170833547557062529 : Int) * 2297669952575 * 2297669952575 := rfl
  have hBridge6 : (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) = N3.frac (9731170833547557062529) (5279287210966002749130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F03LogY ^ 2) = (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) := pow_two q11EdgeS000G031082F03LogY
  have hBridge8 : (q11EdgeS000G031082F03LogY ^ 2) = N3.frac (9731170833547557062529) (5279287210966002749130625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F03LogH2 = N3.frac (324131169622915335744916809583425214168779117160985444711828438582654431264) (1618521803734242949822437304604207393916720970396647974917948141069091796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F03LogH3 = N3.frac (307019800964489922509932602585704310319845904760887) (2146057256101928093351616086970412741877885092578125) := rfl
  have hInt19 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2146057256101928093351616086970412741877885092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1618521803734242949822437304604207393916720970396647974917948141069091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9731170833547557062529 : Int) * (307019800964489922509932602585704310319845904760887 : Int) * (1618521803734242949822437304604207393916720970396647974917948141069091796875 : Int) = (426808876066745780429348662583735385434923081655849728238810368836071889 : Int) * 5279287210966002749130625 * 2146057256101928093351616086970412741877885092578125 := rfl
  have hBridge23 : ((q11EdgeS000G031082F03LogY ^ 2) * q11EdgeS000G031082F03LogH3) = N3.frac (426808876066745780429348662583735385434923081655849728238810368836071889) (1618521803734242949822437304604207393916720970396647974917948141069091796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1618521803734242949822437304604207393916720970396647974917948141069091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1618521803734242949822437304604207393916720970396647974917948141069091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1618521803734242949822437304604207393916720970396647974917948141069091796875 + (426808876066745780429348662583735385434923081655849728238810368836071889 : Int) * 5) * (1618521803734242949822437304604207393916720970396647974917948141069091796875 : Int) = (324131169622915335744916809583425214168779117160985444711828438582654431264 : Int) * 5 * 1618521803734242949822437304604207393916720970396647974917948141069091796875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082F03LogY ^ 2) * q11EdgeS000G031082F03LogH3)) = N3.frac (324131169622915335744916809583425214168779117160985444711828438582654431264) (1618521803734242949822437304604207393916720970396647974917948141069091796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1618521803734242949822437304604207393916720970396647974917948141069091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1618521803734242949822437304604207393916720970396647974917948141069091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (324131169622915335744916809583425214168779117160985444711828438582654431264 : Int) * 1618521803734242949822437304604207393916720970396647974917948141069091796875 = (324131169622915335744916809583425214168779117160985444711828438582654431264 : Int) * 1618521803734242949822437304604207393916720970396647974917948141069091796875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082F03LogY ^ 2) * q11EdgeS000G031082F03LogH3)) = q11EdgeS000G031082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F03LogY ^ 2) 2 3 q11EdgeS000G031082F03LogH3 q11EdgeS000G031082F03LogH2 q11EdgeS000G031082F03LogH3_exact hBridge32
theorem q11EdgeS000G031082F03LogH1_exact : hsum (q11EdgeS000G031082F03LogY ^ 2) 1 5 = q11EdgeS000G031082F03LogH1 := by
  have hBridge1 : q11EdgeS000G031082F03LogY = N3.frac (98646697023) (2297669952575) := rfl
  have hInt2 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98646697023 : Int) * (98646697023 : Int) * (5279287210966002749130625 : Int) = (9731170833547557062529 : Int) * 2297669952575 * 2297669952575 := rfl
  have hBridge6 : (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) = N3.frac (9731170833547557062529) (5279287210966002749130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F03LogY ^ 2) = (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) := pow_two q11EdgeS000G031082F03LogY
  have hBridge8 : (q11EdgeS000G031082F03LogY ^ 2) = N3.frac (9731170833547557062529) (5279287210966002749130625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F03LogH1 = N3.frac (8554103986476050064869628046828821374640312325849134448343002219850649521527841008606148988283316843) (25633924377371446667896204796396985571021042189672245618468616984510245434981834758175249176025390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F03LogH2 = N3.frac (324131169622915335744916809583425214168779117160985444711828438582654431264) (1618521803734242949822437304604207393916720970396647974917948141069091796875) := rfl
  have hInt19 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1618521803734242949822437304604207393916720970396647974917948141069091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8544641459123815555965401598798995190340347396557415206156205661503415144993944919391749725341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9731170833547557062529 : Int) * (324131169622915335744916809583425214168779117160985444711828438582654431264 : Int) * (8544641459123815555965401598798995190340347396557415206156205661503415144993944919391749725341796875 : Int) = (3154175784078169634742149343275394766654976430573080728932186115744792177965363071466420980506656 : Int) * 5279287210966002749130625 * 1618521803734242949822437304604207393916720970396647974917948141069091796875 := rfl
  have hBridge23 : ((q11EdgeS000G031082F03LogY ^ 2) * q11EdgeS000G031082F03LogH2) = N3.frac (3154175784078169634742149343275394766654976430573080728932186115744792177965363071466420980506656) (8544641459123815555965401598798995190340347396557415206156205661503415144993944919391749725341796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8544641459123815555965401598798995190340347396557415206156205661503415144993944919391749725341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25633924377371446667896204796396985571021042189672245618468616984510245434981834758175249176025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8544641459123815555965401598798995190340347396557415206156205661503415144993944919391749725341796875 + (3154175784078169634742149343275394766654976430573080728932186115744792177965363071466420980506656 : Int) * 3) * (25633924377371446667896204796396985571021042189672245618468616984510245434981834758175249176025390625 : Int) = (8554103986476050064869628046828821374640312325849134448343002219850649521527841008606148988283316843 : Int) * 3 * 8544641459123815555965401598798995190340347396557415206156205661503415144993944919391749725341796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082F03LogY ^ 2) * q11EdgeS000G031082F03LogH2)) = N3.frac (8554103986476050064869628046828821374640312325849134448343002219850649521527841008606148988283316843) (25633924377371446667896204796396985571021042189672245618468616984510245434981834758175249176025390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25633924377371446667896204796396985571021042189672245618468616984510245434981834758175249176025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25633924377371446667896204796396985571021042189672245618468616984510245434981834758175249176025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8554103986476050064869628046828821374640312325849134448343002219850649521527841008606148988283316843 : Int) * 25633924377371446667896204796396985571021042189672245618468616984510245434981834758175249176025390625 = (8554103986476050064869628046828821374640312325849134448343002219850649521527841008606148988283316843 : Int) * 25633924377371446667896204796396985571021042189672245618468616984510245434981834758175249176025390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082F03LogY ^ 2) * q11EdgeS000G031082F03LogH2)) = q11EdgeS000G031082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F03LogY ^ 2) 1 4 q11EdgeS000G031082F03LogH2 q11EdgeS000G031082F03LogH1 q11EdgeS000G031082F03LogH2_exact hBridge32
theorem q11EdgeS000G031082F03LogH0_exact : hsum (q11EdgeS000G031082F03LogY ^ 2) 0 6 = q11EdgeS000G031082F03LogH0 := by
  have hBridge1 : q11EdgeS000G031082F03LogY = N3.frac (98646697023) (2297669952575) := rfl
  have hInt2 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98646697023 : Int) * (98646697023 : Int) * (5279287210966002749130625 : Int) = (9731170833547557062529 : Int) * 2297669952575 * 2297669952575 := rfl
  have hBridge6 : (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) = N3.frac (9731170833547557062529) (5279287210966002749130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F03LogY ^ 2) = (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) := pow_two q11EdgeS000G031082F03LogY
  have hBridge8 : (q11EdgeS000G031082F03LogY ^ 2) = N3.frac (9731170833547557062529) (5279287210966002749130625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F03LogH0 = N3.frac (45137363526515687285821541117786873082253895658504334968058667259166383290488289634517449935983141751351790329865038281755524) (45109616377442244410856304612082676369542116593752032705947633915061177700012645807875613288319808818301186803722381591796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F03LogH1 = N3.frac (8554103986476050064869628046828821374640312325849134448343002219850649521527841008606148988283316843) (25633924377371446667896204796396985571021042189672245618468616984510245434981834758175249176025390625) := rfl
  have hInt19 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25633924377371446667896204796396985571021042189672245618468616984510245434981834758175249176025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45109616377442244410856304612082676369542116593752032705947633915061177700012645807875613288319808818301186803722381591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9731170833547557062529 : Int) * (8554103986476050064869628046828821374640312325849134448343002219850649521527841008606148988283316843 : Int) * (45109616377442244410856304612082676369542116593752032705947633915061177700012645807875613288319808818301186803722381591796875 : Int) = (27747149073442874965236505704196712711779064752302262111033344105205590475643826641836647663332933050603526142656689958649 : Int) * 5279287210966002749130625 * 25633924377371446667896204796396985571021042189672245618468616984510245434981834758175249176025390625 := rfl
  have hBridge23 : ((q11EdgeS000G031082F03LogY ^ 2) * q11EdgeS000G031082F03LogH1) = N3.frac (27747149073442874965236505704196712711779064752302262111033344105205590475643826641836647663332933050603526142656689958649) (45109616377442244410856304612082676369542116593752032705947633915061177700012645807875613288319808818301186803722381591796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45109616377442244410856304612082676369542116593752032705947633915061177700012645807875613288319808818301186803722381591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45109616377442244410856304612082676369542116593752032705947633915061177700012645807875613288319808818301186803722381591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45109616377442244410856304612082676369542116593752032705947633915061177700012645807875613288319808818301186803722381591796875 + (27747149073442874965236505704196712711779064752302262111033344105205590475643826641836647663332933050603526142656689958649 : Int) * 1) * (45109616377442244410856304612082676369542116593752032705947633915061177700012645807875613288319808818301186803722381591796875 : Int) = (45137363526515687285821541117786873082253895658504334968058667259166383290488289634517449935983141751351790329865038281755524 : Int) * 1 * 45109616377442244410856304612082676369542116593752032705947633915061177700012645807875613288319808818301186803722381591796875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082F03LogY ^ 2) * q11EdgeS000G031082F03LogH1)) = N3.frac (45137363526515687285821541117786873082253895658504334968058667259166383290488289634517449935983141751351790329865038281755524) (45109616377442244410856304612082676369542116593752032705947633915061177700012645807875613288319808818301186803722381591796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45109616377442244410856304612082676369542116593752032705947633915061177700012645807875613288319808818301186803722381591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45109616377442244410856304612082676369542116593752032705947633915061177700012645807875613288319808818301186803722381591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45137363526515687285821541117786873082253895658504334968058667259166383290488289634517449935983141751351790329865038281755524 : Int) * 45109616377442244410856304612082676369542116593752032705947633915061177700012645807875613288319808818301186803722381591796875 = (45137363526515687285821541117786873082253895658504334968058667259166383290488289634517449935983141751351790329865038281755524 : Int) * 45109616377442244410856304612082676369542116593752032705947633915061177700012645807875613288319808818301186803722381591796875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082F03LogY ^ 2) * q11EdgeS000G031082F03LogH1)) = q11EdgeS000G031082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F03LogY ^ 2) 0 5 q11EdgeS000G031082F03LogH1 q11EdgeS000G031082F03LogH0 q11EdgeS000G031082F03LogH1_exact hBridge32
theorem q11EdgeS000G031082F03LogP0_exact : (q11EdgeS000G031082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G031082F03LogP0 := by
  have hBridge1 : q11EdgeS000G031082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G031082F03LogP1_exact : (q11EdgeS000G031082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G031082F03LogP1 := by
  have hBridge1 : q11EdgeS000G031082F03LogP1 = N3.frac (9731170833547557062529) (5279287210966002749130625) := rfl
  have hBridge2 : q11EdgeS000G031082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082F03LogY = N3.frac (98646697023) (2297669952575) := rfl
  have hInt4 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98646697023 : Int) * (98646697023 : Int) * (5279287210966002749130625 : Int) = (9731170833547557062529 : Int) * 2297669952575 * 2297669952575 := rfl
  have hBridge8 : (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) = N3.frac (9731170833547557062529) (5279287210966002749130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F03LogY ^ 2) = (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) := pow_two q11EdgeS000G031082F03LogY
  have hBridge10 : (q11EdgeS000G031082F03LogY ^ 2) = N3.frac (9731170833547557062529) (5279287210966002749130625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9731170833547557062529 : Int) * (5279287210966002749130625 : Int) = (9731170833547557062529 : Int) * 1 * 5279287210966002749130625 := rfl
  have hBridge15 : (q11EdgeS000G031082F03LogP0 * (q11EdgeS000G031082F03LogY ^ 2)) = N3.frac (9731170833547557062529) (5279287210966002749130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9731170833547557062529 : Int) * 5279287210966002749130625 = (9731170833547557062529 : Int) * 5279287210966002749130625 := rfl
  have hBridge19 : (q11EdgeS000G031082F03LogP0 * (q11EdgeS000G031082F03LogY ^ 2)) = q11EdgeS000G031082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F03LogY ^ 2) 0 q11EdgeS000G031082F03LogP0 q11EdgeS000G031082F03LogP1 q11EdgeS000G031082F03LogP0_exact hBridge19
theorem q11EdgeS000G031082F03LogP2_exact : (q11EdgeS000G031082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G031082F03LogP2 := by
  have hBridge1 : q11EdgeS000G031082F03LogP2 = N3.frac (94695685791686656521870542770039387215875841) (27870873455869196017553455674940425219193312890625) := rfl
  have hBridge2 : q11EdgeS000G031082F03LogP1 = N3.frac (9731170833547557062529) (5279287210966002749130625) := rfl
  have hBridge3 : q11EdgeS000G031082F03LogY = N3.frac (98646697023) (2297669952575) := rfl
  have hInt4 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98646697023 : Int) * (98646697023 : Int) * (5279287210966002749130625 : Int) = (9731170833547557062529 : Int) * 2297669952575 * 2297669952575 := rfl
  have hBridge8 : (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) = N3.frac (9731170833547557062529) (5279287210966002749130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F03LogY ^ 2) = (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) := pow_two q11EdgeS000G031082F03LogY
  have hBridge10 : (q11EdgeS000G031082F03LogY ^ 2) = N3.frac (9731170833547557062529) (5279287210966002749130625) := hBridge9.trans hBridge8
  have hInt11 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27870873455869196017553455674940425219193312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9731170833547557062529 : Int) * (9731170833547557062529 : Int) * (27870873455869196017553455674940425219193312890625 : Int) = (94695685791686656521870542770039387215875841 : Int) * 5279287210966002749130625 * 5279287210966002749130625 := rfl
  have hBridge15 : (q11EdgeS000G031082F03LogP1 * (q11EdgeS000G031082F03LogY ^ 2)) = N3.frac (94695685791686656521870542770039387215875841) (27870873455869196017553455674940425219193312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27870873455869196017553455674940425219193312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27870873455869196017553455674940425219193312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94695685791686656521870542770039387215875841 : Int) * 27870873455869196017553455674940425219193312890625 = (94695685791686656521870542770039387215875841 : Int) * 27870873455869196017553455674940425219193312890625 := rfl
  have hBridge19 : (q11EdgeS000G031082F03LogP1 * (q11EdgeS000G031082F03LogY ^ 2)) = q11EdgeS000G031082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F03LogY ^ 2) 1 q11EdgeS000G031082F03LogP1 q11EdgeS000G031082F03LogP2 q11EdgeS000G031082F03LogP1_exact hBridge19
theorem q11EdgeS000G031082F03LogP3_exact : (q11EdgeS000G031082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G031082F03LogP3 := by
  have hBridge1 : q11EdgeS000G031082F03LogP3 = N3.frac (921499895638844997367180959859207125579901684102101724091937461889) (147138345794022086347494300418564308537883724581513452265268012824462890625) := rfl
  have hBridge2 : q11EdgeS000G031082F03LogP2 = N3.frac (94695685791686656521870542770039387215875841) (27870873455869196017553455674940425219193312890625) := rfl
  have hBridge3 : q11EdgeS000G031082F03LogY = N3.frac (98646697023) (2297669952575) := rfl
  have hInt4 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98646697023 : Int) * (98646697023 : Int) * (5279287210966002749130625 : Int) = (9731170833547557062529 : Int) * 2297669952575 * 2297669952575 := rfl
  have hBridge8 : (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) = N3.frac (9731170833547557062529) (5279287210966002749130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F03LogY ^ 2) = (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) := pow_two q11EdgeS000G031082F03LogY
  have hBridge10 : (q11EdgeS000G031082F03LogY ^ 2) = N3.frac (9731170833547557062529) (5279287210966002749130625) := hBridge9.trans hBridge8
  have hInt11 : (27870873455869196017553455674940425219193312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (147138345794022086347494300418564308537883724581513452265268012824462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94695685791686656521870542770039387215875841 : Int) * (9731170833547557062529 : Int) * (147138345794022086347494300418564308537883724581513452265268012824462890625 : Int) = (921499895638844997367180959859207125579901684102101724091937461889 : Int) * 27870873455869196017553455674940425219193312890625 * 5279287210966002749130625 := rfl
  have hBridge15 : (q11EdgeS000G031082F03LogP2 * (q11EdgeS000G031082F03LogY ^ 2)) = N3.frac (921499895638844997367180959859207125579901684102101724091937461889) (147138345794022086347494300418564308537883724581513452265268012824462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (147138345794022086347494300418564308537883724581513452265268012824462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (147138345794022086347494300418564308537883724581513452265268012824462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (921499895638844997367180959859207125579901684102101724091937461889 : Int) * 147138345794022086347494300418564308537883724581513452265268012824462890625 = (921499895638844997367180959859207125579901684102101724091937461889 : Int) * 147138345794022086347494300418564308537883724581513452265268012824462890625 := rfl
  have hBridge19 : (q11EdgeS000G031082F03LogP2 * (q11EdgeS000G031082F03LogY ^ 2)) = q11EdgeS000G031082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F03LogY ^ 2) 2 q11EdgeS000G031082F03LogP2 q11EdgeS000G031082F03LogP3 q11EdgeS000G031082F03LogP2_exact hBridge19
theorem q11EdgeS000G031082F03LogP4_exact : (q11EdgeS000G031082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G031082F03LogP4 := by
  have hBridge1 : q11EdgeS000G031082F03LogP4 = N3.frac (8967272907557846116164259172639580512158993594439468673310042158553213590101312727457281) (776785587193074141451400145345363199121849763323401382377836878318492285908540447217431793212890625) := rfl
  have hBridge2 : q11EdgeS000G031082F03LogP3 = N3.frac (921499895638844997367180959859207125579901684102101724091937461889) (147138345794022086347494300418564308537883724581513452265268012824462890625) := rfl
  have hBridge3 : q11EdgeS000G031082F03LogY = N3.frac (98646697023) (2297669952575) := rfl
  have hInt4 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98646697023 : Int) * (98646697023 : Int) * (5279287210966002749130625 : Int) = (9731170833547557062529 : Int) * 2297669952575 * 2297669952575 := rfl
  have hBridge8 : (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) = N3.frac (9731170833547557062529) (5279287210966002749130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F03LogY ^ 2) = (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) := pow_two q11EdgeS000G031082F03LogY
  have hBridge10 : (q11EdgeS000G031082F03LogY ^ 2) = N3.frac (9731170833547557062529) (5279287210966002749130625) := hBridge9.trans hBridge8
  have hInt11 : (147138345794022086347494300418564308537883724581513452265268012824462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (776785587193074141451400145345363199121849763323401382377836878318492285908540447217431793212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (921499895638844997367180959859207125579901684102101724091937461889 : Int) * (9731170833547557062529 : Int) * (776785587193074141451400145345363199121849763323401382377836878318492285908540447217431793212890625 : Int) = (8967272907557846116164259172639580512158993594439468673310042158553213590101312727457281 : Int) * 147138345794022086347494300418564308537883724581513452265268012824462890625 * 5279287210966002749130625 := rfl
  have hBridge15 : (q11EdgeS000G031082F03LogP3 * (q11EdgeS000G031082F03LogY ^ 2)) = N3.frac (8967272907557846116164259172639580512158993594439468673310042158553213590101312727457281) (776785587193074141451400145345363199121849763323401382377836878318492285908540447217431793212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (776785587193074141451400145345363199121849763323401382377836878318492285908540447217431793212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (776785587193074141451400145345363199121849763323401382377836878318492285908540447217431793212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8967272907557846116164259172639580512158993594439468673310042158553213590101312727457281 : Int) * 776785587193074141451400145345363199121849763323401382377836878318492285908540447217431793212890625 = (8967272907557846116164259172639580512158993594439468673310042158553213590101312727457281 : Int) * 776785587193074141451400145345363199121849763323401382377836878318492285908540447217431793212890625 := rfl
  have hBridge19 : (q11EdgeS000G031082F03LogP3 * (q11EdgeS000G031082F03LogY ^ 2)) = q11EdgeS000G031082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F03LogY ^ 2) 3 q11EdgeS000G031082F03LogP3 q11EdgeS000G031082F03LogP4 q11EdgeS000G031082F03LogP3_exact hBridge19
theorem q11EdgeS000G031082F03LogP5_exact : (q11EdgeS000G031082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G031082F03LogP5 := by
  have hBridge1 : q11EdgeS000G031082F03LogP5 = N3.frac (87262064574488110998078227880356110558704772917319760438112090434370556994027660034372968189238382947693323649) (4100874216131113128259664055643879669958374235795639336904330355914652518182967800715964844392709892572835163974761962890625) := rfl
  have hBridge2 : q11EdgeS000G031082F03LogP4 = N3.frac (8967272907557846116164259172639580512158993594439468673310042158553213590101312727457281) (776785587193074141451400145345363199121849763323401382377836878318492285908540447217431793212890625) := rfl
  have hBridge3 : q11EdgeS000G031082F03LogY = N3.frac (98646697023) (2297669952575) := rfl
  have hInt4 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98646697023 : Int) * (98646697023 : Int) * (5279287210966002749130625 : Int) = (9731170833547557062529 : Int) * 2297669952575 * 2297669952575 := rfl
  have hBridge8 : (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) = N3.frac (9731170833547557062529) (5279287210966002749130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F03LogY ^ 2) = (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) := pow_two q11EdgeS000G031082F03LogY
  have hBridge10 : (q11EdgeS000G031082F03LogY ^ 2) = N3.frac (9731170833547557062529) (5279287210966002749130625) := hBridge9.trans hBridge8
  have hInt11 : (776785587193074141451400145345363199121849763323401382377836878318492285908540447217431793212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4100874216131113128259664055643879669958374235795639336904330355914652518182967800715964844392709892572835163974761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8967272907557846116164259172639580512158993594439468673310042158553213590101312727457281 : Int) * (9731170833547557062529 : Int) * (4100874216131113128259664055643879669958374235795639336904330355914652518182967800715964844392709892572835163974761962890625 : Int) = (87262064574488110998078227880356110558704772917319760438112090434370556994027660034372968189238382947693323649 : Int) * 776785587193074141451400145345363199121849763323401382377836878318492285908540447217431793212890625 * 5279287210966002749130625 := rfl
  have hBridge15 : (q11EdgeS000G031082F03LogP4 * (q11EdgeS000G031082F03LogY ^ 2)) = N3.frac (87262064574488110998078227880356110558704772917319760438112090434370556994027660034372968189238382947693323649) (4100874216131113128259664055643879669958374235795639336904330355914652518182967800715964844392709892572835163974761962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4100874216131113128259664055643879669958374235795639336904330355914652518182967800715964844392709892572835163974761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4100874216131113128259664055643879669958374235795639336904330355914652518182967800715964844392709892572835163974761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87262064574488110998078227880356110558704772917319760438112090434370556994027660034372968189238382947693323649 : Int) * 4100874216131113128259664055643879669958374235795639336904330355914652518182967800715964844392709892572835163974761962890625 = (87262064574488110998078227880356110558704772917319760438112090434370556994027660034372968189238382947693323649 : Int) * 4100874216131113128259664055643879669958374235795639336904330355914652518182967800715964844392709892572835163974761962890625 := rfl
  have hBridge19 : (q11EdgeS000G031082F03LogP4 * (q11EdgeS000G031082F03LogY ^ 2)) = q11EdgeS000G031082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F03LogY ^ 2) 4 q11EdgeS000G031082F03LogP4 q11EdgeS000G031082F03LogP5 q11EdgeS000G031082F03LogP4_exact hBridge19
theorem q11EdgeS000G031082F03LogP6_exact : (q11EdgeS000G031082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G031082F03LogP6 := by
  have hBridge1 : q11EdgeS000G031082F03LogP6 = N3.frac (849162057662402221398387992573590609544508882430890319779443277832903707270929662368465367211750090256779964878554890170591327448321) (21649692803001216987705886128668413972337661678902926934329586677807898553038465244847492911469829929939480574193864774323783607473433017730712890625) := rfl
  have hBridge2 : q11EdgeS000G031082F03LogP5 = N3.frac (87262064574488110998078227880356110558704772917319760438112090434370556994027660034372968189238382947693323649) (4100874216131113128259664055643879669958374235795639336904330355914652518182967800715964844392709892572835163974761962890625) := rfl
  have hBridge3 : q11EdgeS000G031082F03LogY = N3.frac (98646697023) (2297669952575) := rfl
  have hInt4 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98646697023 : Int) * (98646697023 : Int) * (5279287210966002749130625 : Int) = (9731170833547557062529 : Int) * 2297669952575 * 2297669952575 := rfl
  have hBridge8 : (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) = N3.frac (9731170833547557062529) (5279287210966002749130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F03LogY ^ 2) = (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) := pow_two q11EdgeS000G031082F03LogY
  have hBridge10 : (q11EdgeS000G031082F03LogY ^ 2) = N3.frac (9731170833547557062529) (5279287210966002749130625) := hBridge9.trans hBridge8
  have hInt11 : (4100874216131113128259664055643879669958374235795639336904330355914652518182967800715964844392709892572835163974761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21649692803001216987705886128668413972337661678902926934329586677807898553038465244847492911469829929939480574193864774323783607473433017730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87262064574488110998078227880356110558704772917319760438112090434370556994027660034372968189238382947693323649 : Int) * (9731170833547557062529 : Int) * (21649692803001216987705886128668413972337661678902926934329586677807898553038465244847492911469829929939480574193864774323783607473433017730712890625 : Int) = (849162057662402221398387992573590609544508882430890319779443277832903707270929662368465367211750090256779964878554890170591327448321 : Int) * 4100874216131113128259664055643879669958374235795639336904330355914652518182967800715964844392709892572835163974761962890625 * 5279287210966002749130625 := rfl
  have hBridge15 : (q11EdgeS000G031082F03LogP5 * (q11EdgeS000G031082F03LogY ^ 2)) = N3.frac (849162057662402221398387992573590609544508882430890319779443277832903707270929662368465367211750090256779964878554890170591327448321) (21649692803001216987705886128668413972337661678902926934329586677807898553038465244847492911469829929939480574193864774323783607473433017730712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21649692803001216987705886128668413972337661678902926934329586677807898553038465244847492911469829929939480574193864774323783607473433017730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21649692803001216987705886128668413972337661678902926934329586677807898553038465244847492911469829929939480574193864774323783607473433017730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (849162057662402221398387992573590609544508882430890319779443277832903707270929662368465367211750090256779964878554890170591327448321 : Int) * 21649692803001216987705886128668413972337661678902926934329586677807898553038465244847492911469829929939480574193864774323783607473433017730712890625 = (849162057662402221398387992573590609544508882430890319779443277832903707270929662368465367211750090256779964878554890170591327448321 : Int) * 21649692803001216987705886128668413972337661678902926934329586677807898553038465244847492911469829929939480574193864774323783607473433017730712890625 := rfl
  have hBridge19 : (q11EdgeS000G031082F03LogP5 * (q11EdgeS000G031082F03LogY ^ 2)) = q11EdgeS000G031082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F03LogY ^ 2) 5 q11EdgeS000G031082F03LogP5 q11EdgeS000G031082F03LogP6 q11EdgeS000G031082F03LogP5_exact hBridge19
def q11EdgeS000G031082F03LogPositive : QI := ⟨((3905086459507 : Rat) / 1099511627776), ((976271614877 : Rat) / 274877906944)⟩
theorem q11EdgeS000G031082F03LogPositive_exact : logPos q11EdgeS000G031082F03LogArgument q11EdgeS000G031082F03LogK = q11EdgeS000G031082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G031082F03LogArgument q11EdgeS000G031082F03LogK q11EdgeS000G031082F03LogDown q11EdgeS000G031082F03LogUp q11EdgeS000G031082F03LogY q11EdgeS000G031082F03LogH0 q11EdgeS000G031082F03LogP6 q11EdgeS000G031082F03LogPositive
    q11EdgeS000G031082F03LogDown_exact q11EdgeS000G031082F03LogUp_exact q11EdgeS000G031082F03LogY_exact q11EdgeS000G031082F03LogH0_exact q11EdgeS000G031082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F03LogDown = N3.frac (1198158324799) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G031082F03LogUp = N3.frac (18721223825) (17179869184) := rfl
  have hBridge6 : q11EdgeS000G031082F03LogY = N3.frac (98646697023) (2297669952575) := rfl
  have hBridge7 : q11EdgeS000G031082F03LogH0 = N3.frac (45137363526515687285821541117786873082253895658504334968058667259166383290488289634517449935983141751351790329865038281755524) (45109616377442244410856304612082676369542116593752032705947633915061177700012645807875613288319808818301186803722381591796875) := rfl
  have hBridge8 : q11EdgeS000G031082F03LogP6 = N3.frac (849162057662402221398387992573590609544508882430890319779443277832903707270929662368465367211750090256779964878554890170591327448321) (21649692803001216987705886128668413972337661678902926934329586677807898553038465244847492911469829929939480574193864774323783607473433017730712890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1198158324799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1198158324798 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G031082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2297669952575 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2297669952574 rfl
  have hInt15 : (0 : Int) * 2297669952575 ≤ (98646697023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98646697023 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G031082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45109616377442244410856304612082676369542116593752032705947633915061177700012645807875613288319808818301186803722381591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (103647010122634165015293764233183756785984908208431353528784548938052077744211703470281832945672814928979154675375020345489978790283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98646697023 : Int) * (45137363526515687285821541117786873082253895658504334968058667259166383290488289634517449935983141751351790329865038281755524 : Int) * (103647010122634165015293764233183756785984908208431353528784548938052077744211703470281832945672814928979154675375020345489978790283203125 : Int) = (4452651824217203830541050770293258425231654202985932204926187731604156032003488105305714286641499729981261661358817659860633684584605052 : Int) * 2297669952575 * 45109616377442244410856304612082676369542116593752032705947633915061177700012645807875613288319808818301186803722381591796875 := rfl
  have hBridge21 : (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogH0) = N3.frac (4452651824217203830541050770293258425231654202985932204926187731604156032003488105305714286641499729981261661358817659860633684584605052) (103647010122634165015293764233183756785984908208431353528784548938052077744211703470281832945672814928979154675375020345489978790283203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (103647010122634165015293764233183756785984908208431353528784548938052077744211703470281832945672814928979154675375020345489978790283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (103647010122634165015293764233183756785984908208431353528784548938052077744211703470281832945672814928979154675375020345489978790283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4452651824217203830541050770293258425231654202985932204926187731604156032003488105305714286641499729981261661358817659860633684584605052 : Int) * (103647010122634165015293764233183756785984908208431353528784548938052077744211703470281832945672814928979154675375020345489978790283203125 : Int) = (8905303648434407661082101540586516850463308405971864409852375463208312064006976210611428573282999459962523322717635319721267369169210104 : Int) * 1 * 103647010122634165015293764233183756785984908208431353528784548938052077744211703470281832945672814928979154675375020345489978790283203125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogH0)) = N3.frac (8905303648434407661082101540586516850463308405971864409852375463208312064006976210611428573282999459962523322717635319721267369169210104) (103647010122634165015293764233183756785984908208431353528784548938052077744211703470281832945672814928979154675375020345489978790283203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21649692803001216987705886128668413972337661678902926934329586677807898553038465244847492911469829929939480574193864774323783607473433017730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49743848635935125053809467739305905079721542471651283007229751561418226073320301561279524801004532808667361903528151044876490959078045257421766221523284912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98646697023 : Int) * (849162057662402221398387992573590609544508882430890319779443277832903707270929662368465367211750090256779964878554890170591327448321 : Int) * (49743848635935125053809467739305905079721542471651283007229751561418226073320301561279524801004532808667361903528151044876490959078045257421766221523284912109375 : Int) = (83767032225650247552648947684008166890975059758492365111426325211996464031488880579205687668805949439153477466951385240733363463545905377048383 : Int) * 2297669952575 * 21649692803001216987705886128668413972337661678902926934329586677807898553038465244847492911469829929939480574193864774323783607473433017730712890625 := rfl
  have hBridge31 : (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogP6) = N3.frac (83767032225650247552648947684008166890975059758492365111426325211996464031488880579205687668805949439153477466951385240733363463545905377048383) (49743848635935125053809467739305905079721542471651283007229751561418226073320301561279524801004532808667361903528151044876490959078045257421766221523284912109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2297669952575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (98646697023 : Int) * (98646697023 : Int) * (5279287210966002749130625 : Int) = (9731170833547557062529 : Int) * 2297669952575 * 2297669952575 := rfl
  have hBridge36 : (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) = N3.frac (9731170833547557062529) (5279287210966002749130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G031082F03LogY ^ 2) = (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogY) := pow_two q11EdgeS000G031082F03LogY
  have hBridge38 : (q11EdgeS000G031082F03LogY ^ 2) = N3.frac (9731170833547557062529) (5279287210966002749130625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5279287210966002749130625 - (9731170833547557062529 : Int) * 1) * (5279287210966002749130625 : Int) = (5269556040132455192068096 : Int) * 1 * 5279287210966002749130625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G031082F03LogY ^ 2)) = N3.frac (5269556040132455192068096) (5279287210966002749130625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49743848635935125053809467739305905079721542471651283007229751561418226073320301561279524801004532808667361903528151044876490959078045257421766221523284912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5279287210966002749130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49652157112126962690888667851225522598206208349470621176448228452274935319789050342600606878092205491749782320053055820784351363858987745280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5269556040132455192068096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (83767032225650247552648947684008166890975059758492365111426325211996464031488880579205687668805949439153477466951385240733363463545905377048383 : Int) * 5279287210966002749130625 * (49652157112126962690888667851225522598206208349470621176448228452274935319789050342600606878092205491749782320053055820784351363858987745280000000000000000000000 : Int) = (83767032225650247552648947684008166890975059758492365111426325211996464031488880579205687668805949439153477466951385240733363463545905377048383 : Int) * 49743848635935125053809467739305905079721542471651283007229751561418226073320301561279524801004532808667361903528151044876490959078045257421766221523284912109375 * (5269556040132455192068096 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogP6) / ((1 : Rat) - (q11EdgeS000G031082F03LogY ^ 2))) = N3.frac (83767032225650247552648947684008166890975059758492365111426325211996464031488880579205687668805949439153477466951385240733363463545905377048383) (49652157112126962690888667851225522598206208349470621176448228452274935319789050342600606878092205491749782320053055820784351363858987745280000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49652157112126962690888667851225522598206208349470621176448228452274935319789050342600606878092205491749782320053055820784351363858987745280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24826078556063481345444333925612761299103104174735310588224114226137467659894525171300303439046102745874891160026527910392175681929493872640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (83767032225650247552648947684008166890975059758492365111426325211996464031488880579205687668805949439153477466951385240733363463545905377048383 : Int) * (24826078556063481345444333925612761299103104174735310588224114226137467659894525171300303439046102745874891160026527910392175681929493872640000000000000000000000 : Int) = (83767032225650247552648947684008166890975059758492365111426325211996464031488880579205687668805949439153477466951385240733363463545905377048383 : Int) * 1 * 49652157112126962690888667851225522598206208349470621176448228452274935319789050342600606878092205491749782320053055820784351363858987745280000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogP6) / ((1 : Rat) - (q11EdgeS000G031082F03LogY ^ 2)))) = N3.frac (83767032225650247552648947684008166890975059758492365111426325211996464031488880579205687668805949439153477466951385240733363463545905377048383) (24826078556063481345444333925612761299103104174735310588224114226137467659894525171300303439046102745874891160026527910392175681929493872640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G031082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G031082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G031082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G031082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((18721223825 : Int) * 1099511627776 - (1198158324799 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G031082F03LogUp - q11EdgeS000G031082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198158324799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1198158324799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1198158324799 : Int) = (1 : Int) * 1099511627776 * (1198158324799 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G031082F03LogUp - q11EdgeS000G031082F03LogDown) / q11EdgeS000G031082F03LogDown) = N3.frac (1) (1198158324799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (103647010122634165015293764233183756785984908208431353528784548938052077744211703470281832945672814928979154675375020345489978790283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24826078556063481345444333925612761299103104174735310588224114226137467659894525171300303439046102745874891160026527910392175681929493872640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (273086864116698294799887673181740374290134145922088416470465256487512144258839776884303337829507130204623802760291807014313932501224432599040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((8905303648434407661082101540586516850463308405971864409852375463208312064006976210611428573282999459962523322717635319721267369169210104 : Int) * 24826078556063481345444333925612761299103104174735310588224114226137467659894525171300303439046102745874891160026527910392175681929493872640000000000000000000000 - (83767032225650247552648947684008166890975059758492365111426325211996464031488880579205687668805949439153477466951385240733363463545905377048383 : Int) * 103647010122634165015293764233183756785984908208431353528784548938052077744211703470281832945672814928979154675375020345489978790283203125) * (273086864116698294799887673181740374290134145922088416470465256487512144258839776884303337829507130204623802760291807014313932501224432599040000000000000000000000 : Int) = (23463498314910560648290423834092114482527392114719635412432336319941574663101163349409075190121613976071702919534104111459340822486743770013306994787344102088779 : Int) * 103647010122634165015293764233183756785984908208431353528784548938052077744211703470281832945672814928979154675375020345489978790283203125 * 24826078556063481345444333925612761299103104174735310588224114226137467659894525171300303439046102745874891160026527910392175681929493872640000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogP6) / ((1 : Rat) - (q11EdgeS000G031082F03LogY ^ 2))))) = N3.frac (23463498314910560648290423834092114482527392114719635412432336319941574663101163349409075190121613976071702919534104111459340822486743770013306994787344102088779) (273086864116698294799887673181740374290134145922088416470465256487512144258839776884303337829507130204623802760291807014313932501224432599040000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G031082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (273086864116698294799887673181740374290134145922088416470465256487512144258839776884303337829507130204623802760291807014313932501224432599040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (273086864116698294799887673181740374290134145922088416470465256487512144258839776884303337829507130204623802760291807014313932501224432599040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((23463498314910560648290423834092114482527392114719635412432336319941574663101163349409075190121613976071702919534104111459340822486743770013306994787344102088779 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 273086864116698294799887673181740374290134145922088416470465256487512144258839776884303337829507130204623802760291807014313932501224432599040000000000000000000000) * (273086864116698294799887673181740374290134145922088416470465256487512144258839776884303337829507130204623802760291807014313932501224432599040000000000000000000000 : Int) = (969910447867142173532758754138313880422251251234992843692179201108351450136182341513135194620214937989357018215575422960312823361357383197497378745935915587887179 : Int) * 273086864116698294799887673181740374290134145922088416470465256487512144258839776884303337829507130204623802760291807014313932501224432599040000000000000000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogP6) / ((1 : Rat) - (q11EdgeS000G031082F03LogY ^ 2))))) + ((q11EdgeS000G031082F03LogK : Rat) * L2.lo)) = N3.frac (969910447867142173532758754138313880422251251234992843692179201108351450136182341513135194620214937989357018215575422960312823361357383197497378745935915587887179) (273086864116698294799887673181740374290134145922088416470465256487512144258839776884303337829507130204623802760291807014313932501224432599040000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (103647010122634165015293764233183756785984908208431353528784548938052077744211703470281832945672814928979154675375020345489978790283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24826078556063481345444333925612761299103104174735310588224114226137467659894525171300303439046102745874891160026527910392175681929493872640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (54617372823339658959977534636348074858026829184417683294093051297502428851767955376860667565901426040924760552058361402862786500244886519808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((8905303648434407661082101540586516850463308405971864409852375463208312064006976210611428573282999459962523322717635319721267369169210104 : Int) * 24826078556063481345444333925612761299103104174735310588224114226137467659894525171300303439046102745874891160026527910392175681929493872640000000000000000000000 + (83767032225650247552648947684008166890975059758492365111426325211996464031488880579205687668805949439153477466951385240733363463545905377048383 : Int) * 103647010122634165015293764233183756785984908208431353528784548938052077744211703470281832945672814928979154675375020345489978790283203125) * (54617372823339658959977534636348074858026829184417683294093051297502428851767955376860667565901426040924760552058361402862786500244886519808000000000000000000000 : Int) = (4692699662982112498233026559679512128160848232579861402776730201354721422896063602666256776575397343719366326652998354567169019083443813229460638559452479430641 : Int) * 103647010122634165015293764233183756785984908208431353528784548938052077744211703470281832945672814928979154675375020345489978790283203125 * 24826078556063481345444333925612761299103104174735310588224114226137467659894525171300303439046102745874891160026527910392175681929493872640000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogP6) / ((1 : Rat) - (q11EdgeS000G031082F03LogY ^ 2))))) = N3.frac (4692699662982112498233026559679512128160848232579861402776730201354721422896063602666256776575397343719366326652998354567169019083443813229460638559452479430641) (54617372823339658959977534636348074858026829184417683294093051297502428851767955376860667565901426040924760552058361402862786500244886519808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (54617372823339658959977534636348074858026829184417683294093051297502428851767955376860667565901426040924760552058361402862786500244886519808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198158324799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (54617372823339658959977534636348074858026829184417683294093051297502428851767955376860667565901426040924760552058361402862786500244886519808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4692699662982112498233026559679512128160848232579861402776730201354721422896063602666256776575397343719366326652998354567169019083443813229460638559452479430641 : Int) * 1198158324799 + (1 : Int) * 54617372823339658959977534636348074858026829184417683294093051297502428851767955376860667565901426040924760552058361402862786500244886519808000000000000000000000) * (54617372823339658959977534636348074858026829184417683294093051297502428851767955376860667565901426040924760552058361402862786500244886519808000000000000000000000 : Int) = (4692699663027696935358647775742278623619588328923333863771779121917116951325533831541135621473221106192797375340227900243606646876771335021460638559452479430641 : Int) * 54617372823339658959977534636348074858026829184417683294093051297502428851767955376860667565901426040924760552058361402862786500244886519808000000000000000000000 * 1198158324799 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogP6) / ((1 : Rat) - (q11EdgeS000G031082F03LogY ^ 2))))) + ((q11EdgeS000G031082F03LogUp - q11EdgeS000G031082F03LogDown) / q11EdgeS000G031082F03LogDown)) = N3.frac (4692699663027696935358647775742278623619588328923333863771779121917116951325533831541135621473221106192797375340227900243606646876771335021460638559452479430641) (54617372823339658959977534636348074858026829184417683294093051297502428851767955376860667565901426040924760552058361402862786500244886519808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G031082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (54617372823339658959977534636348074858026829184417683294093051297502428851767955376860667565901426040924760552058361402862786500244886519808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (54617372823339658959977534636348074858026829184417683294093051297502428851767955376860667565901426040924760552058361402862786500244886519808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4692699663027696935358647775742278623619588328923333863771779121917116951325533831541135621473221106192797375340227900243606646876771335021460638559452479430641 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 54617372823339658959977534636348074858026829184417683294093051297502428851767955376860667565901426040924760552058361402862786500244886519808000000000000000000000) * (54617372823339658959977534636348074858026829184417683294093051297502428851767955376860667565901426040924760552058361402862786500244886519808000000000000000000000 : Int) = (193982089573474019512525400700703330106364247826159715894011286225521180462412234720773871651750725685734163772377998800218926957411191027532588921290391209189361 : Int) * 54617372823339658959977534636348074858026829184417683294093051297502428851767955376860667565901426040924760552058361402862786500244886519808000000000000000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogP6) / ((1 : Rat) - (q11EdgeS000G031082F03LogY ^ 2))))) + ((q11EdgeS000G031082F03LogUp - q11EdgeS000G031082F03LogDown) / q11EdgeS000G031082F03LogDown)) + ((q11EdgeS000G031082F03LogK : Rat) * L2.hi)) = N3.frac (193982089573474019512525400700703330106364247826159715894011286225521180462412234720773871651750725685734163772377998800218926957411191027532588921290391209189361) (54617372823339658959977534636348074858026829184417683294093051297502428851767955376860667565901426040924760552058361402862786500244886519808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (273086864116698294799887673181740374290134145922088416470465256487512144258839776884303337829507130204623802760291807014313932501224432599040000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905086459507 : Int) * 273086864116698294799887673181740374290134145922088416470465256487512144258839776884303337829507130204623802760291807014313932501224432599040000000000000000000000 ≤ (969910447867142173532758754138313880422251251234992843692179201108351450136182341513135194620214937989357018215575422960312823361357383197497378745935915587887179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4131687624739495956438913947531156864155717633813601463304104705482290748475635174547498082409299770389715886733918383719815766066867363904092618764170930683904 rfl
  have hInt114 : (969910447867142173532758754138313880422251251234992843692179201108351450136182341513135194620214937989357018215575422960312823361357383197497378745935915587887179 : Int) * 1099511627776 < ((3905086459507 : Int)+1) * 273086864116698294799887673181740374290134145922088416470465256487512144258839776884303337829507130204623802760291807014313932501224432599040000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268955176491958798843448759234209217425978428288274815007161151782029853510364141709755839747097830434234086873557888630594116735157565235135907381235829069316095 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogP6) / ((1 : Rat) - (q11EdgeS000G031082F03LogY ^ 2))))) + ((q11EdgeS000G031082F03LogK : Rat) * L2.lo))) = N3.frac (3905086459507) 1099511627776 := root129_rdn_cert (3905086459507 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (54617372823339658959977534636348074858026829184417683294093051297502428851767955376860667565901426040924760552058361402862786500244886519808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905086459508 : Int)-1) * 54617372823339658959977534636348074858026829184417683294093051297502428851767955376860667565901426040924760552058361402862786500244886519808000000000000000000000 < (193982089573474019512525400700703330106364247826159715894011286225521180462412234720773871651750725685734163772377998800218926957411191027532588921290391209189361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50947361742888799662003073885029284715627469168993669963947727708232401234676244855634781793538958572176915256786775741486385523229332320805980803635242531291135 rfl
  have hInt118 : (193982089573474019512525400700703330106364247826159715894011286225521180462412234720773871651750725685734163772377998800218926957411191027532588921290391209189361 : Int) * 1099511627776 ≤ (3905086459508 : Int) * 54617372823339658959977534636348074858026829184417683294093051297502428851767955376860667565901426040924760552058361402862786500244886519808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3670011080450859297974460751318790142399360015424013330145323589270027617091710521225885772362467468747845295271585661376400977015554199002019196364757468708864 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogP6) / ((1 : Rat) - (q11EdgeS000G031082F03LogY ^ 2))))) + ((q11EdgeS000G031082F03LogUp - q11EdgeS000G031082F03LogDown) / q11EdgeS000G031082F03LogDown)) + ((q11EdgeS000G031082F03LogK : Rat) * L2.hi))) = N3.frac (3905086459508) 1099511627776 := root129_rup_cert (3905086459508 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G031082F03LogPositive.lo = N3.frac (3905086459507) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G031082F03LogPositive.hi = N3.frac (976271614877) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905086459507 : Int) * 1099511627776 = (3905086459507 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogP6) / ((1 : Rat) - (q11EdgeS000G031082F03LogY ^ 2))))) + ((q11EdgeS000G031082F03LogK : Rat) * L2.lo))) = q11EdgeS000G031082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905086459508 : Int) * 274877906944 = (976271614877 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082F03LogY * q11EdgeS000G031082F03LogP6) / ((1 : Rat) - (q11EdgeS000G031082F03LogY ^ 2))))) + ((q11EdgeS000G031082F03LogUp - q11EdgeS000G031082F03LogDown) / q11EdgeS000G031082F03LogDown)) + ((q11EdgeS000G031082F03LogK : Rat) * L2.hi))) = q11EdgeS000G031082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G031082F03LogValue : QI := ⟨((3905086459507 : Rat) / 1099511627776), ((976271614877 : Rat) / 274877906944)⟩
theorem q11EdgeS000G031082F03LogValue_exact : logI q11EdgeS000G031082F03LogArgument = q11EdgeS000G031082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G031082F03LogArgument q11EdgeS000G031082F03LogK q11EdgeS000G031082F03LogPositive q11EdgeS000G031082F03LogValue q11EdgeS000G031082F03LogK_exact q11EdgeS000G031082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F03LogArgument = N3.frac (872793348475684480722770036627064799651529401) (25029205641900528618149519113985010025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25029205641900528618149519113985010025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25029205641900528618149519113985010024999999 rfl
  have hInt7 : (0 : Int) * 25029205641900528618149519113985010025000000 < (872793348475684480722770036627064799651529401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872793348475684480722770036627064799651529400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G031082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082F03LogPositive.lo = N3.frac (3905086459507) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G031082F03LogPositive.hi = N3.frac (976271614877) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G031082F03LogValue.lo = N3.frac (3905086459507) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G031082F03LogValue.hi = N3.frac (976271614877) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3905086459507 : Int) * 1099511627776 = (3905086459507 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G031082F03LogPositive.lo = q11EdgeS000G031082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (976271614877 : Int) * 274877906944 = (976271614877 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G031082F03LogPositive.hi = q11EdgeS000G031082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G031082F03AtanMagnitude : Rat := ((29541780450314299686549 : Rat) / 276688093550000000000)
def q11EdgeS000G031082F03AtanReduced : Rat := ((276688093550000000000 : Rat) / 29541780450314299686549)
def q11EdgeS000G031082F03AtanRatio : Rat := ((276688093550000000000 : Rat) / 29541780450314299686549)
def q11EdgeS000G031082F03AtanDown : Rat := ((10298017637 : Rat) / 1099511627776)
def q11EdgeS000G031082F03AtanUp : Rat := ((5149008819 : Rat) / 549755813888)
def q11EdgeS000G031082F03AtanIndex : Nat := 0
theorem q11EdgeS000G031082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G031082F03AtanArgument = q11EdgeS000G031082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G031082F03AtanArgument = N3.frac (29541780450314299686549) (276688093550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (0 : Int) * 276688093550000000000 ≤ (29541780450314299686549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29541780450314299686549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G031082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G031082F03AtanMagnitude = N3.frac (29541780450314299686549) (276688093550000000000) := rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29541780450314299686549 : Int) * 276688093550000000000 = (29541780450314299686549 : Int) * 276688093550000000000 := rfl
  have hBridge11 : q11EdgeS000G031082F03AtanArgument = q11EdgeS000G031082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G031082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G031082F03AtanMagnitude = q11EdgeS000G031082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G031082F03AtanMagnitude = N3.frac (29541780450314299686549) (276688093550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (1 : Int) * 276688093550000000000 < (29541780450314299686549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29265092356764299686548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G031082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29541780450314299686549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29541780450314299686549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 276688093550000000000 * (29541780450314299686549 : Int) = (276688093550000000000 : Int) * 1 * (29541780450314299686549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G031082F03AtanMagnitude) = N3.frac (276688093550000000000) (29541780450314299686549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G031082F03AtanReduced = N3.frac (276688093550000000000) (29541780450314299686549) := rfl
  have hInt14 : (29541780450314299686549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29541780450314299686549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (276688093550000000000 : Int) * 29541780450314299686549 = (276688093550000000000 : Int) * 29541780450314299686549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G031082F03AtanMagnitude) = q11EdgeS000G031082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G031082F03AtanIndex_exact : atIdx q11EdgeS000G031082F03AtanReduced = q11EdgeS000G031082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G031082F03AtanReduced = N3.frac (276688093550000000000) (29541780450314299686549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29541780450314299686549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29541780450314299686548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (276688093550000000000 : Int) * 8 < (1 : Int) * 29541780450314299686549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27328275701914299686548 rfl
  have hBridge13 : q11EdgeS000G031082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G031082F03AtanIndex]
theorem q11EdgeS000G031082F03AtanRatio_exact : (q11EdgeS000G031082F03AtanReduced - (q11EdgeS000G031082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G031082F03AtanReduced * ((q11EdgeS000G031082F03AtanIndex : Rat) / 4)) = q11EdgeS000G031082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G031082F03AtanReduced = N3.frac (276688093550000000000) (29541780450314299686549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G031082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G031082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G031082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G031082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29541780450314299686549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29541780450314299686549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((276688093550000000000 : Int) * 1 - (0 : Int) * 29541780450314299686549) * (29541780450314299686549 : Int) = (276688093550000000000 : Int) * 29541780450314299686549 * 1 := rfl
  have hBridge16 : (q11EdgeS000G031082F03AtanReduced - ((q11EdgeS000G031082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (276688093550000000000) (29541780450314299686549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29541780450314299686549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (276688093550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29541780450314299686549 * 1 := rfl
  have hBridge22 : (q11EdgeS000G031082F03AtanReduced * ((q11EdgeS000G031082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G031082F03AtanReduced * ((q11EdgeS000G031082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29541780450314299686549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29541780450314299686549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (276688093550000000000 : Int) * 1 * (29541780450314299686549 : Int) = (276688093550000000000 : Int) * 29541780450314299686549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082F03AtanReduced - ((q11EdgeS000G031082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082F03AtanReduced * ((q11EdgeS000G031082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (276688093550000000000) (29541780450314299686549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G031082F03AtanRatio = N3.frac (276688093550000000000) (29541780450314299686549) := rfl
  have hInt35 : (29541780450314299686549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29541780450314299686549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (276688093550000000000 : Int) * 29541780450314299686549 = (276688093550000000000 : Int) * 29541780450314299686549 := rfl
  have hBridge38 : ((q11EdgeS000G031082F03AtanReduced - ((q11EdgeS000G031082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082F03AtanReduced * ((q11EdgeS000G031082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G031082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G031082F03AtanDown_exact : rdn q11EdgeS000G031082F03AtanRatio = q11EdgeS000G031082F03AtanDown := by
  have hBridge1 : q11EdgeS000G031082F03AtanRatio = N3.frac (276688093550000000000) (29541780450314299686549) := rfl
  have hInt2 : 0 < (29541780450314299686549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10298017637 : Int) * 29541780450314299686549 ≤ (276688093550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19680206079414826335287 rfl
  have hInt4 : (276688093550000000000 : Int) * 1099511627776 < ((10298017637 : Int)+1) * 29541780450314299686549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9861574370899473351261 rfl
  have hBridge5 : (rdn q11EdgeS000G031082F03AtanRatio) = N3.frac (10298017637) 1099511627776 := root129_rdn_cert (10298017637 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082F03AtanDown = N3.frac (10298017637) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10298017637 : Int) * 1099511627776 = (10298017637 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G031082F03AtanRatio) = q11EdgeS000G031082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G031082F03AtanUp_exact : rup q11EdgeS000G031082F03AtanRatio = q11EdgeS000G031082F03AtanUp := by
  have hBridge1 : q11EdgeS000G031082F03AtanRatio = N3.frac (276688093550000000000) (29541780450314299686549) := rfl
  have hInt2 : 0 < (29541780450314299686549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10298017638 : Int)-1) * 29541780450314299686549 < (276688093550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19680206079414826335286 rfl
  have hInt4 : (276688093550000000000 : Int) * 1099511627776 ≤ (10298017638 : Int) * 29541780450314299686549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9861574370899473351262 rfl
  have hBridge5 : (rup q11EdgeS000G031082F03AtanRatio) = N3.frac (10298017638) 1099511627776 := root129_rup_cert (10298017638 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082F03AtanUp = N3.frac (5149008819) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10298017638 : Int) * 549755813888 = (5149008819 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G031082F03AtanRatio) = q11EdgeS000G031082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G031082F03AtanH0 : Rat := ((8947234211149065106789540579941514613767854976303523146475570837144963098453061426842769920104640530487401081284679775717213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G031082F03AtanH1 : Rat := ((2466935185370949880197932797879648905506907796557774171387348437568964834191492961925097990766936283 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G031082F03AtanH2 : Rat := ((1224348300564910796390973523336882243491882343339754525142660892825518420013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G031082F03AtanH3 : Rat := ((144678790974898375334704840909357286738160319756879 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G031082F03AtanH4 : Rat := ((13297229573255653254194015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G031082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082F03AtanP1 : Rat := ((106049167251963063769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G031082F03AtanP2 : Rat := ((11246425874834835118426046349861160485361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G031082F03AtanP3 : Rat := ((1192674098587164446765769739792749218486467007956356633985609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G031082F03AtanP4 : Rat := ((126482094958154486429478033324161054014161835148084593778319841375525193095300321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G031082F03AtanP5 : Rat := ((13413320842595999300737141929609539583884167521642204714227105897819843757450169560619800274329169849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G031082F03AtanP6 : Rat := ((1422471505440705258192828970911776208841454721603546507952271143297138251428437816644519464641289393972810099360419100881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G031082F03AtanH6_exact : hsum (-q11EdgeS000G031082F03AtanDown ^ 2) 6 0 = q11EdgeS000G031082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G031082F03AtanDown = N3.frac (10298017637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10298017637 : Int) * (10298017637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106049167251963063769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F03AtanDown ^ 2) = (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) := pow_two q11EdgeS000G031082F03AtanDown
  have hBridge8 : (q11EdgeS000G031082F03AtanDown ^ 2) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F03AtanDown ^ 2)) = N3.frac (-106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G031082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G031082F03AtanH5_exact : hsum (-q11EdgeS000G031082F03AtanDown ^ 2) 5 1 = q11EdgeS000G031082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G031082F03AtanDown = N3.frac (10298017637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10298017637 : Int) * (10298017637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106049167251963063769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F03AtanDown ^ 2) = (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) := pow_two q11EdgeS000G031082F03AtanDown
  have hBridge8 : (q11EdgeS000G031082F03AtanDown ^ 2) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F03AtanDown ^ 2)) = N3.frac (-106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-106049167251963063769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F03AtanDown ^ 2)) * q11EdgeS000G031082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082F03AtanDown ^ 2)) * q11EdgeS000G031082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082F03AtanDown ^ 2)) * q11EdgeS000G031082F03AtanH6)) = q11EdgeS000G031082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F03AtanDown ^ 2) 5 0 q11EdgeS000G031082F03AtanH6 q11EdgeS000G031082F03AtanH5 q11EdgeS000G031082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3677658b506e6dc3 : q11EdgeS000G031082F03AtanH4 = N3.frac (13297229573255653254194015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G031082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F03AtanH4_exact : hsum (-q11EdgeS000G031082F03AtanDown ^ 2) 4 2 = q11EdgeS000G031082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G031082F03AtanDown = N3.frac (10298017637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10298017637 : Int) * (10298017637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106049167251963063769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F03AtanDown ^ 2) = (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) := pow_two q11EdgeS000G031082F03AtanDown
  have hBridge8 : (q11EdgeS000G031082F03AtanDown ^ 2) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F03AtanDown ^ 2)) = N3.frac (-106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F03AtanH4 = N3.frac (13297229573255653254194015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3677658b506e6dc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-106049167251963063769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-106049167251963063769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F03AtanDown ^ 2)) * q11EdgeS000G031082F03AtanH5) = N3.frac (-106049167251963063769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-106049167251963063769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297229573255653254194015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082F03AtanDown ^ 2)) * q11EdgeS000G031082F03AtanH5)) = N3.frac (13297229573255653254194015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297229573255653254194015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297229573255653254194015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082F03AtanDown ^ 2)) * q11EdgeS000G031082F03AtanH5)) = q11EdgeS000G031082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F03AtanDown ^ 2) 4 1 q11EdgeS000G031082F03AtanH5 q11EdgeS000G031082F03AtanH4 q11EdgeS000G031082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f721d9c97d9e845e : q11EdgeS000G031082F03AtanH3 = N3.frac (144678790974898375334704840909357286738160319756879) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G031082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F03AtanH3_exact : hsum (-q11EdgeS000G031082F03AtanDown ^ 2) 3 3 = q11EdgeS000G031082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G031082F03AtanDown = N3.frac (10298017637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10298017637 : Int) * (10298017637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106049167251963063769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F03AtanDown ^ 2) = (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) := pow_two q11EdgeS000G031082F03AtanDown
  have hBridge8 : (q11EdgeS000G031082F03AtanDown ^ 2) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F03AtanDown ^ 2)) = N3.frac (-106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F03AtanH3 = N3.frac (144678790974898375334704840909357286738160319756879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f721d9c97d9e845e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F03AtanH4 = N3.frac (13297229573255653254194015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3677658b506e6dc3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-106049167251963063769 : Int) * (13297229573255653254194015 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1410160123001938208565361364961743968143142535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F03AtanDown ^ 2)) * q11EdgeS000G031082F03AtanH4) = N3.frac (-1410160123001938208565361364961743968143142535) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1410160123001938208565361364961743968143142535 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144678790974898375334704840909357286738160319756879 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082F03AtanDown ^ 2)) * q11EdgeS000G031082F03AtanH4)) = N3.frac (144678790974898375334704840909357286738160319756879) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144678790974898375334704840909357286738160319756879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144678790974898375334704840909357286738160319756879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082F03AtanDown ^ 2)) * q11EdgeS000G031082F03AtanH4)) = q11EdgeS000G031082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F03AtanDown ^ 2) 3 2 q11EdgeS000G031082F03AtanH4 q11EdgeS000G031082F03AtanH3 q11EdgeS000G031082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f8ceef9411c5ac48 : q11EdgeS000G031082F03AtanH2 = N3.frac (1224348300564910796390973523336882243491882343339754525142660892825518420013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G031082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F03AtanH2_exact : hsum (-q11EdgeS000G031082F03AtanDown ^ 2) 2 4 = q11EdgeS000G031082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G031082F03AtanDown = N3.frac (10298017637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10298017637 : Int) * (10298017637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106049167251963063769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F03AtanDown ^ 2) = (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) := pow_two q11EdgeS000G031082F03AtanDown
  have hBridge8 : (q11EdgeS000G031082F03AtanDown ^ 2) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F03AtanDown ^ 2)) = N3.frac (-106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F03AtanH2 = N3.frac (1224348300564910796390973523336882243491882343339754525142660892825518420013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f8ceef9411c5ac48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F03AtanH3 = N3.frac (144678790974898375334704840909357286738160319756879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f721d9c97d9e845e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-106049167251963063769 : Int) * (144678790974898375334704840909357286738160319756879 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-15343065301908802050328935592057595312799439009882567122440934053416951 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F03AtanDown ^ 2)) * q11EdgeS000G031082F03AtanH3) = N3.frac (-15343065301908802050328935592057595312799439009882567122440934053416951) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-15343065301908802050328935592057595312799439009882567122440934053416951 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224348300564910796390973523336882243491882343339754525142660892825518420013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082F03AtanDown ^ 2)) * q11EdgeS000G031082F03AtanH3)) = N3.frac (1224348300564910796390973523336882243491882343339754525142660892825518420013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224348300564910796390973523336882243491882343339754525142660892825518420013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224348300564910796390973523336882243491882343339754525142660892825518420013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082F03AtanDown ^ 2)) * q11EdgeS000G031082F03AtanH3)) = q11EdgeS000G031082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F03AtanDown ^ 2) 2 3 q11EdgeS000G031082F03AtanH3 q11EdgeS000G031082F03AtanH2 q11EdgeS000G031082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a30b925047287701 : q11EdgeS000G031082F03AtanH1 = N3.frac (2466935185370949880197932797879648905506907796557774171387348437568964834191492961925097990766936283) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G031082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F03AtanH1_exact : hsum (-q11EdgeS000G031082F03AtanDown ^ 2) 1 5 = q11EdgeS000G031082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G031082F03AtanDown = N3.frac (10298017637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10298017637 : Int) * (10298017637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106049167251963063769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F03AtanDown ^ 2) = (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) := pow_two q11EdgeS000G031082F03AtanDown
  have hBridge8 : (q11EdgeS000G031082F03AtanDown ^ 2) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F03AtanDown ^ 2)) = N3.frac (-106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F03AtanH1 = N3.frac (2466935185370949880197932797879648905506907796557774171387348437568964834191492961925097990766936283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a30b925047287701
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F03AtanH2 = N3.frac (1224348300564910796390973523336882243491882343339754525142660892825518420013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f8ceef9411c5ac48
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-106049167251963063769 : Int) * (1224348300564910796390973523336882243491882343339754525142660892825518420013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-129841117701264968317272746183786859215926764159777901484619465698949085146873351423219644808997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F03AtanDown ^ 2)) * q11EdgeS000G031082F03AtanH2) = N3.frac (-129841117701264968317272746183786859215926764159777901484619465698949085146873351423219644808997) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-129841117701264968317272746183786859215926764159777901484619465698949085146873351423219644808997 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466935185370949880197932797879648905506907796557774171387348437568964834191492961925097990766936283 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082F03AtanDown ^ 2)) * q11EdgeS000G031082F03AtanH2)) = N3.frac (2466935185370949880197932797879648905506907796557774171387348437568964834191492961925097990766936283) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466935185370949880197932797879648905506907796557774171387348437568964834191492961925097990766936283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466935185370949880197932797879648905506907796557774171387348437568964834191492961925097990766936283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082F03AtanDown ^ 2)) * q11EdgeS000G031082F03AtanH2)) = q11EdgeS000G031082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F03AtanDown ^ 2) 1 4 q11EdgeS000G031082F03AtanH2 q11EdgeS000G031082F03AtanH1 q11EdgeS000G031082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ba5ca1e8baba04b8 : q11EdgeS000G031082F03AtanH0 = N3.frac (8947234211149065106789540579941514613767854976303523146475570837144963098453061426842769920104640530487401081284679775717213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G031082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F03AtanH0_exact : hsum (-q11EdgeS000G031082F03AtanDown ^ 2) 0 6 = q11EdgeS000G031082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G031082F03AtanDown = N3.frac (10298017637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10298017637 : Int) * (10298017637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106049167251963063769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F03AtanDown ^ 2) = (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) := pow_two q11EdgeS000G031082F03AtanDown
  have hBridge8 : (q11EdgeS000G031082F03AtanDown ^ 2) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F03AtanDown ^ 2)) = N3.frac (-106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F03AtanH0 = N3.frac (8947234211149065106789540579941514613767854976303523146475570837144963098453061426842769920104640530487401081284679775717213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ba5ca1e8baba04b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F03AtanH1 = N3.frac (2466935185370949880197932797879648905506907796557774171387348437568964834191492961925097990766936283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a30b925047287701
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-106049167251963063769 : Int) * (2466935185370949880197932797879648905506907796557774171387348437568964834191492961925097990766936283 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-261616422073156368219351048921530784575595849736325482663833268380911835293312548951229011037055438003409600890288830627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F03AtanDown ^ 2)) * q11EdgeS000G031082F03AtanH1) = N3.frac (-261616422073156368219351048921530784575595849736325482663833268380911835293312548951229011037055438003409600890288830627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-261616422073156368219351048921530784575595849736325482663833268380911835293312548951229011037055438003409600890288830627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947234211149065106789540579941514613767854976303523146475570837144963098453061426842769920104640530487401081284679775717213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082F03AtanDown ^ 2)) * q11EdgeS000G031082F03AtanH1)) = N3.frac (8947234211149065106789540579941514613767854976303523146475570837144963098453061426842769920104640530487401081284679775717213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947234211149065106789540579941514613767854976303523146475570837144963098453061426842769920104640530487401081284679775717213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947234211149065106789540579941514613767854976303523146475570837144963098453061426842769920104640530487401081284679775717213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082F03AtanDown ^ 2)) * q11EdgeS000G031082F03AtanH1)) = q11EdgeS000G031082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F03AtanDown ^ 2) 0 5 q11EdgeS000G031082F03AtanH1 q11EdgeS000G031082F03AtanH0 q11EdgeS000G031082F03AtanH1_exact hBridge33
theorem q11EdgeS000G031082F03AtanP0_exact : (q11EdgeS000G031082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G031082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G031082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f812589ca1809b98 : q11EdgeS000G031082F03AtanP1 = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G031082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F03AtanP1_exact : (q11EdgeS000G031082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G031082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G031082F03AtanP1 = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f812589ca1809b98
  have hBridge2 : q11EdgeS000G031082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082F03AtanDown = N3.frac (10298017637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10298017637 : Int) * (10298017637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106049167251963063769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F03AtanDown ^ 2) = (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) := pow_two q11EdgeS000G031082F03AtanDown
  have hBridge10 : (q11EdgeS000G031082F03AtanDown ^ 2) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (106049167251963063769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106049167251963063769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F03AtanP0 * (q11EdgeS000G031082F03AtanDown ^ 2)) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106049167251963063769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (106049167251963063769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F03AtanP0 * (q11EdgeS000G031082F03AtanDown ^ 2)) = q11EdgeS000G031082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F03AtanDown ^ 2) 0 q11EdgeS000G031082F03AtanP0 q11EdgeS000G031082F03AtanP1 q11EdgeS000G031082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a13f2ca342b81b6e : q11EdgeS000G031082F03AtanP2 = N3.frac (11246425874834835118426046349861160485361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G031082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F03AtanP2_exact : (q11EdgeS000G031082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G031082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G031082F03AtanP2 = N3.frac (11246425874834835118426046349861160485361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a13f2ca342b81b6e
  have hBridge2 : q11EdgeS000G031082F03AtanP1 = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f812589ca1809b98
  have hBridge3 : q11EdgeS000G031082F03AtanDown = N3.frac (10298017637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10298017637 : Int) * (10298017637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106049167251963063769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F03AtanDown ^ 2) = (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) := pow_two q11EdgeS000G031082F03AtanDown
  have hBridge10 : (q11EdgeS000G031082F03AtanDown ^ 2) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106049167251963063769 : Int) * (106049167251963063769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11246425874834835118426046349861160485361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F03AtanP1 * (q11EdgeS000G031082F03AtanDown ^ 2)) = N3.frac (11246425874834835118426046349861160485361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11246425874834835118426046349861160485361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11246425874834835118426046349861160485361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F03AtanP1 * (q11EdgeS000G031082F03AtanDown ^ 2)) = q11EdgeS000G031082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F03AtanDown ^ 2) 1 q11EdgeS000G031082F03AtanP1 q11EdgeS000G031082F03AtanP2 q11EdgeS000G031082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5927546430b1b3cd : q11EdgeS000G031082F03AtanP3 = N3.frac (1192674098587164446765769739792749218486467007956356633985609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G031082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F03AtanP3_exact : (q11EdgeS000G031082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G031082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G031082F03AtanP3 = N3.frac (1192674098587164446765769739792749218486467007956356633985609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5927546430b1b3cd
  have hBridge2 : q11EdgeS000G031082F03AtanP2 = N3.frac (11246425874834835118426046349861160485361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a13f2ca342b81b6e
  have hBridge3 : q11EdgeS000G031082F03AtanDown = N3.frac (10298017637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10298017637 : Int) * (10298017637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106049167251963063769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F03AtanDown ^ 2) = (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) := pow_two q11EdgeS000G031082F03AtanDown
  have hBridge10 : (q11EdgeS000G031082F03AtanDown ^ 2) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11246425874834835118426046349861160485361 : Int) * (106049167251963063769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1192674098587164446765769739792749218486467007956356633985609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F03AtanP2 * (q11EdgeS000G031082F03AtanDown ^ 2)) = N3.frac (1192674098587164446765769739792749218486467007956356633985609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1192674098587164446765769739792749218486467007956356633985609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1192674098587164446765769739792749218486467007956356633985609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F03AtanP2 * (q11EdgeS000G031082F03AtanDown ^ 2)) = q11EdgeS000G031082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F03AtanDown ^ 2) 2 q11EdgeS000G031082F03AtanP2 q11EdgeS000G031082F03AtanP3 q11EdgeS000G031082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_684b7d788fdfb84a : q11EdgeS000G031082F03AtanP4 = N3.frac (126482094958154486429478033324161054014161835148084593778319841375525193095300321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G031082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F03AtanP4_exact : (q11EdgeS000G031082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G031082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G031082F03AtanP4 = N3.frac (126482094958154486429478033324161054014161835148084593778319841375525193095300321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_684b7d788fdfb84a
  have hBridge2 : q11EdgeS000G031082F03AtanP3 = N3.frac (1192674098587164446765769739792749218486467007956356633985609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5927546430b1b3cd
  have hBridge3 : q11EdgeS000G031082F03AtanDown = N3.frac (10298017637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10298017637 : Int) * (10298017637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106049167251963063769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F03AtanDown ^ 2) = (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) := pow_two q11EdgeS000G031082F03AtanDown
  have hBridge10 : (q11EdgeS000G031082F03AtanDown ^ 2) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1192674098587164446765769739792749218486467007956356633985609 : Int) * (106049167251963063769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (126482094958154486429478033324161054014161835148084593778319841375525193095300321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F03AtanP3 * (q11EdgeS000G031082F03AtanDown ^ 2)) = N3.frac (126482094958154486429478033324161054014161835148084593778319841375525193095300321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126482094958154486429478033324161054014161835148084593778319841375525193095300321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (126482094958154486429478033324161054014161835148084593778319841375525193095300321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F03AtanP3 * (q11EdgeS000G031082F03AtanDown ^ 2)) = q11EdgeS000G031082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F03AtanDown ^ 2) 3 q11EdgeS000G031082F03AtanP3 q11EdgeS000G031082F03AtanP4 q11EdgeS000G031082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8a16fbd746e0bd0d : q11EdgeS000G031082F03AtanP5 = N3.frac (13413320842595999300737141929609539583884167521642204714227105897819843757450169560619800274329169849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G031082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F03AtanP5_exact : (q11EdgeS000G031082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G031082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G031082F03AtanP5 = N3.frac (13413320842595999300737141929609539583884167521642204714227105897819843757450169560619800274329169849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a16fbd746e0bd0d
  have hBridge2 : q11EdgeS000G031082F03AtanP4 = N3.frac (126482094958154486429478033324161054014161835148084593778319841375525193095300321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_684b7d788fdfb84a
  have hBridge3 : q11EdgeS000G031082F03AtanDown = N3.frac (10298017637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10298017637 : Int) * (10298017637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106049167251963063769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F03AtanDown ^ 2) = (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) := pow_two q11EdgeS000G031082F03AtanDown
  have hBridge10 : (q11EdgeS000G031082F03AtanDown ^ 2) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126482094958154486429478033324161054014161835148084593778319841375525193095300321 : Int) * (106049167251963063769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (13413320842595999300737141929609539583884167521642204714227105897819843757450169560619800274329169849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F03AtanP4 * (q11EdgeS000G031082F03AtanDown ^ 2)) = N3.frac (13413320842595999300737141929609539583884167521642204714227105897819843757450169560619800274329169849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13413320842595999300737141929609539583884167521642204714227105897819843757450169560619800274329169849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (13413320842595999300737141929609539583884167521642204714227105897819843757450169560619800274329169849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F03AtanP4 * (q11EdgeS000G031082F03AtanDown ^ 2)) = q11EdgeS000G031082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F03AtanDown ^ 2) 4 q11EdgeS000G031082F03AtanP4 q11EdgeS000G031082F03AtanP5 q11EdgeS000G031082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_527e4d9afa1f1ce5 : q11EdgeS000G031082F03AtanP6 = N3.frac (1422471505440705258192828970911776208841454721603546507952271143297138251428437816644519464641289393972810099360419100881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G031082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F03AtanP6_exact : (q11EdgeS000G031082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G031082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G031082F03AtanP6 = N3.frac (1422471505440705258192828970911776208841454721603546507952271143297138251428437816644519464641289393972810099360419100881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_527e4d9afa1f1ce5
  have hBridge2 : q11EdgeS000G031082F03AtanP5 = N3.frac (13413320842595999300737141929609539583884167521642204714227105897819843757450169560619800274329169849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a16fbd746e0bd0d
  have hBridge3 : q11EdgeS000G031082F03AtanDown = N3.frac (10298017637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10298017637 : Int) * (10298017637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (106049167251963063769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F03AtanDown ^ 2) = (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanDown) := pow_two q11EdgeS000G031082F03AtanDown
  have hBridge10 : (q11EdgeS000G031082F03AtanDown ^ 2) = N3.frac (106049167251963063769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13413320842595999300737141929609539583884167521642204714227105897819843757450169560619800274329169849 : Int) * (106049167251963063769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1422471505440705258192828970911776208841454721603546507952271143297138251428437816644519464641289393972810099360419100881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F03AtanP5 * (q11EdgeS000G031082F03AtanDown ^ 2)) = N3.frac (1422471505440705258192828970911776208841454721603546507952271143297138251428437816644519464641289393972810099360419100881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1422471505440705258192828970911776208841454721603546507952271143297138251428437816644519464641289393972810099360419100881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1422471505440705258192828970911776208841454721603546507952271143297138251428437816644519464641289393972810099360419100881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F03AtanP5 * (q11EdgeS000G031082F03AtanDown ^ 2)) = q11EdgeS000G031082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F03AtanDown ^ 2) 5 q11EdgeS000G031082F03AtanP5 q11EdgeS000G031082F03AtanP6 q11EdgeS000G031082F03AtanP5_exact hBridge19
def q11EdgeS000G031082F03AtanSeries : QI := ⟨((1448056284246374368135499252954062563750510983531888704828971311893332125685514279220136904599872103735187193068593063396127169947088303315754478298296812103523 : Rat) / (45045 * 2 ^ 520)), ((1448056284386993531584483224531698603493730911431887329527352329032614545416849893446058732967173722870816227509310358930457610117980275920883980758564903786653 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G031082F03AtanShifted : QI := ⟨((1448056284246374368135499252954062563750510983531888704828971311893332125685514279220136904599872103735187193068593063396127169947088303315754478298296812103523 : Rat) / (45045 * 2 ^ 520)), ((1448056284386993531584483224531698603493730911431887329527352329032614545416849893446058732967173722870816227509310358930457610117980275920883980758564903786653 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G031082F03AtanPositive : QI := ⟨((4604655113949488577973344274421580923466465730888041513330651094068489980797709032200072425254562322079737094258612398229838323367711260620405358644560175569826801909075686807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4604655113952170675679605832917657399110989718307867105722201831447119100673555315741245479188805908835590380657971249597916769203539376288336627381092123320575884336309062249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G031082F03AtanValue : QI := ⟨((1716811109645 : Rat) / 1099511627776), ((1716811109647 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8e6d3919f303d003 : q11EdgeS000G031082F03AtanSeries.lo = N3.frac (1448056284246374368135499252954062563750510983531888704828971311893332125685514279220136904599872103735187193068593063396127169947088303315754478298296812103523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_48ee9207bf54405c : q11EdgeS000G031082F03AtanSeries.hi = N3.frac (1448056284386993531584483224531698603493730911431887329527352329032614545416849893446058732967173722870816227509310358930457610117980275920883980758564903786653) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F03AtanSeries_exact : atser q11EdgeS000G031082F03AtanRatio = q11EdgeS000G031082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G031082F03AtanRatio q11EdgeS000G031082F03AtanDown q11EdgeS000G031082F03AtanUp q11EdgeS000G031082F03AtanH0 q11EdgeS000G031082F03AtanP6 q11EdgeS000G031082F03AtanSeries
    q11EdgeS000G031082F03AtanDown_exact q11EdgeS000G031082F03AtanUp_exact q11EdgeS000G031082F03AtanH0_exact q11EdgeS000G031082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F03AtanDown = N3.frac (10298017637) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G031082F03AtanUp = N3.frac (5149008819) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G031082F03AtanH0 = N3.frac (8947234211149065106789540579941514613767854976303523146475570837144963098453061426842769920104640530487401081284679775717213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ba5ca1e8baba04b8
  have hBridge7 : q11EdgeS000G031082F03AtanP6 = N3.frac (1422471505440705258192828970911776208841454721603546507952271143297138251428437816644519464641289393972810099360419100881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_527e4d9afa1f1ce5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (10298017637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10298017637 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G031082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (10298017637 : Int) * (8947234211149065106789540579941514613767854976303523146475570837144963098453061426842769920104640530487401081284679775717213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (92138775708782854505779977339364925921074613569631898427643162870561684713583793990271229863170669068504292541362502948233063798485681 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanH0) = N3.frac (92138775708782854505779977339364925921074613569631898427643162870561684713583793990271229863170669068504292541362502948233063798485681) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10298017637 : Int) * (1422471505440705258192828970911776208841454721603546507952271143297138251428437816644519464641289393972810099360419100881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (14648636651158324206588391489374031369646296059810246860642248987880084044837393079163033606265796057553039901665318320584220238197 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanP6) = N3.frac (14648636651158324206588391489374031369646296059810246860642248987880084044837393079163033606265796057553039901665318320584220238197) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14648636651158324206588391489374031369646296059810246860642248987880084044837393079163033606265796057553039901665318320584220238197 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (14648636651158324206588391489374031369646296059810246860642248987880084044837393079163033606265796057553039901665318320584220238197 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanP6) / (13 : Rat)) = N3.frac (14648636651158324206588391489374031369646296059810246860642248987880084044837393079163033606265796057553039901665318320584220238197) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((92138775708782854505779977339364925921074613569631898427643162870561684713583793990271229863170669068504292541362502948233063798485681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (14648636651158324206588391489374031369646296059810246860642248987880084044837393079163033606265796057553039901665318320584220238197 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1448056284246374368135499252954062563750510983531888704828971311893332125685514279220136904599872103735187193068593063396127169947088303315754478298296812103523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanH0) - ((q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanP6) / (13 : Rat))) = N3.frac (1448056284246374368135499252954062563750510983531888704828971311893332125685514279220136904599872103735187193068593063396127169947088303315754478298296812103523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((92138775708782854505779977339364925921074613569631898427643162870561684713583793990271229863170669068504292541362502948233063798485681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (14648636651158324206588391489374031369646296059810246860642248987880084044837393079163033606265796057553039901665318320584220238197 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1448056284246374368135499354469114556277697735189441726191008703542163820170525023470922390608854534458321231668415954818093848789654821856410439946943062808733 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanH0) + ((q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanP6) / (13 : Rat))) = N3.frac (1448056284246374368135499354469114556277697735189441726191008703542163820170525023470922390608854534458321231668415954818093848789654821856410439946943062808733) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5149008819 : Int) * 1099511627776 - (10298017637 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G031082F03AtanUp - q11EdgeS000G031082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1448056284246374368135499354469114556277697735189441726191008703542163820170525023470922390608854534458321231668415954818093848789654821856410439946943062808733 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1448056284386993531584483224531698603493730911431887329527352329032614545416849893446058732967173722870816227509310358930457610117980275920883980758564903786653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanH0) + ((q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G031082F03AtanUp - q11EdgeS000G031082F03AtanDown)) = N3.frac (1448056284386993531584483224531698603493730911431887329527352329032614545416849893446058732967173722870816227509310358930457610117980275920883980758564903786653) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G031082F03AtanSeries.lo = N3.frac (1448056284246374368135499252954062563750510983531888704828971311893332125685514279220136904599872103735187193068593063396127169947088303315754478298296812103523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e6d3919f303d003
  have hBridge52 : q11EdgeS000G031082F03AtanSeries.hi = N3.frac (1448056284386993531584483224531698603493730911431887329527352329032614545416849893446058732967173722870816227509310358930457610117980275920883980758564903786653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48ee9207bf54405c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1448056284246374368135499252954062563750510983531888704828971311893332125685514279220136904599872103735187193068593063396127169947088303315754478298296812103523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1448056284246374368135499252954062563750510983531888704828971311893332125685514279220136904599872103735187193068593063396127169947088303315754478298296812103523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanH0) - ((q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanP6) / (13 : Rat))) = q11EdgeS000G031082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1448056284386993531584483224531698603493730911431887329527352329032614545416849893446058732967173722870816227509310358930457610117980275920883980758564903786653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1448056284386993531584483224531698603493730911431887329527352329032614545416849893446058732967173722870816227509310358930457610117980275920883980758564903786653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanH0) + ((q11EdgeS000G031082F03AtanDown * q11EdgeS000G031082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G031082F03AtanUp - q11EdgeS000G031082F03AtanDown)) = q11EdgeS000G031082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_61a73d4e13ab268e : q11EdgeS000G031082F03AtanShifted.lo = N3.frac (1448056284246374368135499252954062563750510983531888704828971311893332125685514279220136904599872103735187193068593063396127169947088303315754478298296812103523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5affbc6b2dbf0c96 : q11EdgeS000G031082F03AtanShifted.hi = N3.frac (1448056284386993531584483224531698603493730911431887329527352329032614545416849893446058732967173722870816227509310358930457610117980275920883980758564903786653) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F03AtanShifted_exact : atanS q11EdgeS000G031082F03AtanReduced = q11EdgeS000G031082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G031082F03AtanReduced q11EdgeS000G031082F03AtanRatio q11EdgeS000G031082F03AtanIndex q11EdgeS000G031082F03AtanSeries q11EdgeS000G031082F03AtanShifted
    q11EdgeS000G031082F03AtanIndex_exact q11EdgeS000G031082F03AtanRatio_exact q11EdgeS000G031082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F03AtanSeries.lo = N3.frac (1448056284246374368135499252954062563750510983531888704828971311893332125685514279220136904599872103735187193068593063396127169947088303315754478298296812103523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e6d3919f303d003
  have hBridge5 : q11EdgeS000G031082F03AtanSeries.hi = N3.frac (1448056284386993531584483224531698603493730911431887329527352329032614545416849893446058732967173722870816227509310358930457610117980275920883980758564903786653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48ee9207bf54405c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1448056284246374368135499252954062563750510983531888704828971311893332125685514279220136904599872103735187193068593063396127169947088303315754478298296812103523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1448056284246374368135499252954062563750510983531888704828971311893332125685514279220136904599872103735187193068593063396127169947088303315754478298296812103523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G031082F03AtanSeries.lo) = N3.frac (1448056284246374368135499252954062563750510983531888704828971311893332125685514279220136904599872103735187193068593063396127169947088303315754478298296812103523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1448056284386993531584483224531698603493730911431887329527352329032614545416849893446058732967173722870816227509310358930457610117980275920883980758564903786653 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1448056284386993531584483224531698603493730911431887329527352329032614545416849893446058732967173722870816227509310358930457610117980275920883980758564903786653 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G031082F03AtanSeries.hi) = N3.frac (1448056284386993531584483224531698603493730911431887329527352329032614545416849893446058732967173722870816227509310358930457610117980275920883980758564903786653) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G031082F03AtanShifted.lo = N3.frac (1448056284246374368135499252954062563750510983531888704828971311893332125685514279220136904599872103735187193068593063396127169947088303315754478298296812103523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61a73d4e13ab268e
  have hBridge17 : q11EdgeS000G031082F03AtanShifted.hi = N3.frac (1448056284386993531584483224531698603493730911431887329527352329032614545416849893446058732967173722870816227509310358930457610117980275920883980758564903786653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5affbc6b2dbf0c96
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1448056284246374368135499252954062563750510983531888704828971311893332125685514279220136904599872103735187193068593063396127169947088303315754478298296812103523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1448056284246374368135499252954062563750510983531888704828971311893332125685514279220136904599872103735187193068593063396127169947088303315754478298296812103523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G031082F03AtanSeries.lo) = q11EdgeS000G031082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1448056284386993531584483224531698603493730911431887329527352329032614545416849893446058732967173722870816227509310358930457610117980275920883980758564903786653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1448056284386993531584483224531698603493730911431887329527352329032614545416849893446058732967173722870816227509310358930457610117980275920883980758564903786653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G031082F03AtanSeries.hi) = q11EdgeS000G031082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G031082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a701041b39834fb6 : q11EdgeS000G031082F03AtanPositive.lo = N3.frac (4604655113949488577973344274421580923466465730888041513330651094068489980797709032200072425254562322079737094258612398229838323367711260620405358644560175569826801909075686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_787ab7ccbb816bcd : q11EdgeS000G031082F03AtanPositive.hi = N3.frac (4604655113952170675679605832917657399110989718307867105722201831447119100673555315741245479188805908835590380657971249597916769203539376288336627381092123320575884336309062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F03AtanPositive_exact : atanP q11EdgeS000G031082F03AtanMagnitude = q11EdgeS000G031082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G031082F03AtanMagnitude q11EdgeS000G031082F03AtanReduced q11EdgeS000G031082F03AtanShifted q11EdgeS000G031082F03AtanPositive
    q11EdgeS000G031082F03AtanReduced_exact q11EdgeS000G031082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F03AtanMagnitude = N3.frac (29541780450314299686549) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (1 : Int) * 276688093550000000000 < (29541780450314299686549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29265092356764299686548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G031082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G031082F03AtanShifted.lo = N3.frac (1448056284246374368135499252954062563750510983531888704828971311893332125685514279220136904599872103735187193068593063396127169947088303315754478298296812103523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61a73d4e13ab268e
  have hBridge24 : q11EdgeS000G031082F03AtanShifted.hi = N3.frac (1448056284386993531584483224531698603493730911431887329527352329032614545416849893446058732967173722870816227509310358930457610117980275920883980758564903786653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5affbc6b2dbf0c96
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1448056284386993531584483224531698603493730911431887329527352329032614545416849893446058732967173722870816227509310358930457610117980275920883980758564903786653 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4604655113949488577973344274421580923466465730888041513330651094068489980797709032200072425254562322079737094258612398229838323367711260620405358644560175569826801909075686807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082F03AtanShifted.hi) = N3.frac (4604655113949488577973344274421580923466465730888041513330651094068489980797709032200072425254562322079737094258612398229838323367711260620405358644560175569826801909075686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1448056284246374368135499252954062563750510983531888704828971311893332125685514279220136904599872103735187193068593063396127169947088303315754478298296812103523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4604655113952170675679605832917657399110989718307867105722201831447119100673555315741245479188805908835590380657971249597916769203539376288336627381092123320575884336309062249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082F03AtanShifted.lo) = N3.frac (4604655113952170675679605832917657399110989718307867105722201831447119100673555315741245479188805908835590380657971249597916769203539376288336627381092123320575884336309062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G031082F03AtanPositive.lo = N3.frac (4604655113949488577973344274421580923466465730888041513330651094068489980797709032200072425254562322079737094258612398229838323367711260620405358644560175569826801909075686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a701041b39834fb6
  have hBridge46 : q11EdgeS000G031082F03AtanPositive.hi = N3.frac (4604655113952170675679605832917657399110989718307867105722201831447119100673555315741245479188805908835590380657971249597916769203539376288336627381092123320575884336309062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_787ab7ccbb816bcd
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4604655113949488577973344274421580923466465730888041513330651094068489980797709032200072425254562322079737094258612398229838323367711260620405358644560175569826801909075686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4604655113949488577973344274421580923466465730888041513330651094068489980797709032200072425254562322079737094258612398229838323367711260620405358644560175569826801909075686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082F03AtanShifted.hi) = q11EdgeS000G031082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4604655113952170675679605832917657399110989718307867105722201831447119100673555315741245479188805908835590380657971249597916769203539376288336627381092123320575884336309062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4604655113952170675679605832917657399110989718307867105722201831447119100673555315741245479188805908835590380657971249597916769203539376288336627381092123320575884336309062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082F03AtanShifted.lo) = q11EdgeS000G031082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G031082F03AtanValue_exact : atanI q11EdgeS000G031082F03AtanArgument = q11EdgeS000G031082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G031082F03AtanArgument q11EdgeS000G031082F03AtanMagnitude q11EdgeS000G031082F03AtanPositive q11EdgeS000G031082F03AtanValue
    q11EdgeS000G031082F03AtanMagnitude_exact q11EdgeS000G031082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F03AtanArgument = N3.frac (29541780450314299686549) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (0 : Int) * 276688093550000000000 ≤ (29541780450314299686549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29541780450314299686549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G031082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082F03AtanPositive.lo = N3.frac (4604655113949488577973344274421580923466465730888041513330651094068489980797709032200072425254562322079737094258612398229838323367711260620405358644560175569826801909075686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a701041b39834fb6
  have hBridge10 : q11EdgeS000G031082F03AtanPositive.hi = N3.frac (4604655113952170675679605832917657399110989718307867105722201831447119100673555315741245479188805908835590380657971249597916769203539376288336627381092123320575884336309062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_787ab7ccbb816bcd
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1716811109645 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4604655113949488577973344274421580923466465730888041513330651094068489980797709032200072425254562322079737094258612398229838323367711260620405358644560175569826801909075686807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 698843335176142932120784450339486022517906395932091888121288328693884084469369167099457002296592282107927159776173643347057280756938092227579375820428949440112748749737951232 rfl
  have hInt13 : (4604655113949488577973344274421580923466465730888041513330651094068489980797709032200072425254562322079737094258612398229838323367711260620405358644560175569826801909075686807 : Int) * 1099511627776 < ((1716811109645 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2250154263477491278574098147532498053714066423348105180724208864823922852711602139394881023879814773069306653954345224625146545665250058374164294684839888959887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G031082F03AtanPositive.lo) = N3.frac (1716811109645) 1099511627776 := root129_rdn_cert (1716811109645 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1716811109647 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4604655113952170675679605832917657399110989718307867105722201831447119100673555315741245479188805908835590380657971249597916769203539376288336627381092123320575884336309062249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 698843351388430811061590097759290094936516961109326823345381965262059389203619908354325917337107251728866016515231281586473773328668712618976453769065653945878453218101428223 rfl
  have hInt17 : (4604655113952170675679605832917657399110989718307867105722201831447119100673555315741245479188805908835590380657971249597916769203539376288336627381092123320575884336309062249 : Int) * 1099511627776 ≤ (1716811109647 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2250154247265203399633292500112693981295455858170870245500115228255747547977351398140012108839299803448367797215287586385730053093519437982767216736203184454121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G031082F03AtanPositive.hi) = N3.frac (1716811109647) 1099511627776 := root129_rup_cert (1716811109647 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G031082F03AtanValue.lo = N3.frac (1716811109645) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G031082F03AtanValue.hi = N3.frac (1716811109647) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1716811109645 : Int) * 1099511627776 = (1716811109645 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G031082F03AtanPositive.lo) = q11EdgeS000G031082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1716811109647 : Int) * 1099511627776 = (1716811109647 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G031082F03AtanPositive.hi) = q11EdgeS000G031082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G031082F03 : EV := ⟨⟨((5132021894249 : Rat) / 1099511627776), ((5132021894253 : Rat) / 1099511627776)⟩, ⟨((3905086459507 : Rat) / 2199023255552), ((976271614877 : Rat) / 549755813888)⟩, ⟨((1716811109645 : Rat) / 1099511627776), ((1716811109647 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G031082F03AtU_exact : edge q11EdgeS000G031082F03U q11EdgeS000G031082Y = q11EdgeS000G031082F03 := by
  refine q11Edge082_exact q11EdgeS000G031082F03U q11EdgeS000G031082Y q11EdgeS000G031082F03LogArgument q11EdgeS000G031082F03AtanArgument q11EdgeS000G031082F03LogValue q11EdgeS000G031082F03AtanValue q11EdgeS000G031082F03
    q11EdgeS000G031082F03LogArgument_exact q11EdgeS000G031082F03AtanArgument_exact q11EdgeS000G031082F03LogValue_exact q11EdgeS000G031082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F03U = N3.frac (29541780450314299686549) (5002919711718401005000) := rfl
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
  have hInt18 : (0 : Int) * 5002919711718401005000 ≤ (29541780450314299686549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29541780450314299686549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G031082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000583942343680201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000583942343680200 rfl
  have hInt22 : (0 : Int) * 1000583942343680201 ≤ (55337618710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55337618710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G031082F03LogValue.lo = N3.frac (3905086459507) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G031082F03LogValue.hi = N3.frac (976271614877) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3905086459507 : Int) * (2199023255552 : Int) = (3905086459507 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F03LogValue.lo) = N3.frac (3905086459507) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (976271614877 : Int) * (549755813888 : Int) = (976271614877 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F03LogValue.hi) = N3.frac (976271614877) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G031082F03AtanValue.lo = N3.frac (1716811109645) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G031082F03AtanValue.hi = N3.frac (1716811109647) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3905086459507 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706063203955 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F03LogValue.lo) - (1 : Rat)) = N3.frac (1706063203955) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2200307358345654300455785725952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29541780450314299686549 : Int) * (1706063203955 : Int) * (2200307358345654300455785725952000 : Int) = (10080028921119679361997167831420259 : Int) * 5002919711718401005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F03LogValue.lo) - (1 : Rat))) = N3.frac (10080028921119679361997167831420259) (2200307358345654300455785725952000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (55337618710000000 : Int) * (1716811109645 : Int) * (8594950618537712111155412992 : Int) = (742220613926773542640234375 : Int) * 1000583942343680201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G031082Y * q11EdgeS000G031082F03AtanValue.lo) = N3.frac (742220613926773542640234375) (8594950618537712111155412992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2200307358345654300455785725952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2200307358345654300455785725952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((10080028921119679361997167831420259 : Int) * 8594950618537712111155412992 + (742220613926773542640234375 : Int) * 2200307358345654300455785725952000) * (2200307358345654300455785725952000 : Int) = (10270037398284933388913067831420259 : Int) * 2200307358345654300455785725952000 * 8594950618537712111155412992 := rfl
  have hBridge57 : ((q11EdgeS000G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F03AtanValue.lo)) = N3.frac (10270037398284933388913067831420259) (2200307358345654300455785725952000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((976271614877 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (426515800989 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F03LogValue.hi) - (1 : Rat)) = N3.frac (426515800989) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2750384197932067875569732157440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29541780450314299686549 : Int) * (426515800989 : Int) * (2750384197932067875569732157440000 : Int) = (12600036151406984647609038364196961 : Int) * 5002919711718401005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F03LogValue.hi) - (1 : Rat))) = N3.frac (12600036151406984647609038364196961) (2750384197932067875569732157440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (55337618710000000 : Int) * (1716811109647 : Int) * (8594950618537712111155412992 : Int) = (742220613927638192932578125 : Int) * 1000583942343680201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G031082Y * q11EdgeS000G031082F03AtanValue.hi) = N3.frac (742220613927638192932578125) (8594950618537712111155412992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2750384197932067875569732157440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2750384197932067875569732157440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12600036151406984647609038364196961 : Int) * 8594950618537712111155412992 + (742220613927638192932578125 : Int) * 2750384197932067875569732157440000) * (2750384197932067875569732157440000 : Int) = (12837546747863828869347463364196961 : Int) * 2750384197932067875569732157440000 * 8594950618537712111155412992 := rfl
  have hBridge77 : ((q11EdgeS000G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F03AtanValue.hi)) = N3.frac (12837546747863828869347463364196961) (2750384197932067875569732157440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2200307358345654300455785725952000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5132021894249 : Int) * 2200307358345654300455785725952000 ≤ (10270037398284933388913067831420259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1585119177124837310952692183465984 rfl
  have hInt80 : (10270037398284933388913067831420259 : Int) * 1099511627776 < ((5132021894249 : Int)+1) * 2200307358345654300455785725952000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615188181220816989503093542486015 rfl
  have hBridge81 : (rdn ((q11EdgeS000G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F03AtanValue.lo))) = N3.frac (5132021894249) 1099511627776 := root129_rdn_cert (5132021894249 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2750384197932067875569732157440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5132021894253 : Int)-1) * 2750384197932067875569732157440000 < (12837546747863828869347463364196961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2154850931316814163218213147508735 rfl
  have hInt84 : (12837546747863828869347463364196961 : Int) * 1099511627776 ≤ (5132021894253 : Int) * 2750384197932067875569732157440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595533266615253712351519009931264 rfl
  have hBridge85 : (rup ((q11EdgeS000G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F03AtanValue.hi))) = N3.frac (5132021894253) 1099511627776 := root129_rup_cert (5132021894253 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G031082F03.g.lo = N3.frac (5132021894249) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5132021894249 : Int) * 1099511627776 = (5132021894249 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F03AtanValue.lo))) = q11EdgeS000G031082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G031082F03.g.hi = N3.frac (5132021894253) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5132021894253 : Int) * 1099511627776 = (5132021894253 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F03AtanValue.hi))) = q11EdgeS000G031082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G031082F03.l.lo = N3.frac (3905086459507) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3905086459507 : Int) * 2199023255552 = (3905086459507 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F03LogValue.lo) = q11EdgeS000G031082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G031082F03.l.hi = N3.frac (976271614877) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (976271614877 : Int) * 549755813888 = (976271614877 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F03LogValue.hi) = q11EdgeS000G031082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G031082F03.a.lo = N3.frac (1716811109645) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1716811109645 : Int) * 1099511627776 = (1716811109645 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G031082F03AtanValue.lo = q11EdgeS000G031082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G031082F03.a.hi = N3.frac (1716811109647) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1716811109647 : Int) * 1099511627776 = (1716811109647 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G031082F03AtanValue.hi = q11EdgeS000G031082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G031082F03_exact : edge (q11EdgeS000G031082X + frequencyEdge 3) q11EdgeS000G031082Y = q11EdgeS000G031082F03 := by
  rw [q11EdgeS000G031082F03U_exact]
  exact q11EdgeS000G031082F03AtU_exact

end Li2Lean.P0.Q11Data
end
