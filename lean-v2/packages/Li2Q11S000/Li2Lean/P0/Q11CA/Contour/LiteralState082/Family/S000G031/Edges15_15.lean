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
def q11EdgeS000G031082E2U : Rat := ((2025722035863094159049 : Rat) / 5002919711718401005000)
def q11EdgeS000G031082E2LogArgument : Rat := ((4180106067693652489878139416814500508584401 : Rat) / 25029205641900528618149519113985010025000000)
def q11EdgeS000G031082E2AtanArgument : Rat := ((2025722035863094159049 : Rat) / 276688093550000000000)
theorem q11EdgeS000G031082E2U_exact : q11EdgeS000G031082X - 2 = q11EdgeS000G031082E2U := by
  have hBridge1 : q11EdgeS000G031082X = N3.frac (12031561459299896169049) (5002919711718401005000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031561459299896169049 : Int) * 1 - (2 : Int) * 5002919711718401005000) * (5002919711718401005000 : Int) = (2025722035863094159049 : Int) * 5002919711718401005000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G031082X - (2 : Rat)) = N3.frac (2025722035863094159049) (5002919711718401005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G031082E2U = N3.frac (2025722035863094159049) (5002919711718401005000) := rfl
  have hInt9 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2025722035863094159049 : Int) * 5002919711718401005000 = (2025722035863094159049 : Int) * 5002919711718401005000 := rfl
  have hBridge12 : (q11EdgeS000G031082X - (2 : Rat)) = q11EdgeS000G031082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G031082E2LogArgument_exact : q11EdgeS000G031082E2U ^ 2 + q11EdgeS000G031082Y ^ 2 = q11EdgeS000G031082E2LogArgument := by
  have hBridge1 : q11EdgeS000G031082E2U = N3.frac (2025722035863094159049) (5002919711718401005000) := rfl
  have hInt2 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2025722035863094159049 : Int) * (2025722035863094159049 : Int) * (25029205641900528618149519113985010025000000 : Int) = (4103549766581318938275639416814500508584401 : Int) * 5002919711718401005000 * 5002919711718401005000 := rfl
  have hBridge6 : (q11EdgeS000G031082E2U * q11EdgeS000G031082E2U) = N3.frac (4103549766581318938275639416814500508584401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E2U ^ 2) = (q11EdgeS000G031082E2U * q11EdgeS000G031082E2U) := pow_two q11EdgeS000G031082E2U
  have hBridge8 : (q11EdgeS000G031082E2U ^ 2) = N3.frac (4103549766581318938275639416814500508584401) (25029205641900528618149519113985010025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4103549766581318938275639416814500508584401 : Int) * 1001168225676021144725980764559400401 + (3062252044493342064100000000000000 : Int) * 25029205641900528618149519113985010025000000) * (25029205641900528618149519113985010025000000 : Int) = (4180106067693652489878139416814500508584401 : Int) * 25029205641900528618149519113985010025000000 * 1001168225676021144725980764559400401 := rfl
  have hBridge21 : ((q11EdgeS000G031082E2U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = N3.frac (4180106067693652489878139416814500508584401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G031082E2LogArgument = N3.frac (4180106067693652489878139416814500508584401) (25029205641900528618149519113985010025000000) := rfl
  have hInt23 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4180106067693652489878139416814500508584401 : Int) * 25029205641900528618149519113985010025000000 = (4180106067693652489878139416814500508584401 : Int) * 25029205641900528618149519113985010025000000 := rfl
  have hBridge26 : ((q11EdgeS000G031082E2U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = q11EdgeS000G031082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G031082E2AtanArgument_exact : q11EdgeS000G031082E2U / q11EdgeS000G031082Y = q11EdgeS000G031082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G031082E2U = N3.frac (2025722035863094159049) (5002919711718401005000) := rfl
  have hBridge2 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55337618710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2025722035863094159049 : Int) * 1000583942343680201 * (276688093550000000000 : Int) = (2025722035863094159049 : Int) * 5002919711718401005000 * (55337618710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G031082E2U / q11EdgeS000G031082Y) = N3.frac (2025722035863094159049) (276688093550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G031082E2AtanArgument = N3.frac (2025722035863094159049) (276688093550000000000) := rfl
  have hInt10 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2025722035863094159049 : Int) * 276688093550000000000 = (2025722035863094159049 : Int) * 276688093550000000000 := rfl
  have hBridge13 : (q11EdgeS000G031082E2U / q11EdgeS000G031082Y) = q11EdgeS000G031082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G031082E2LogK : Int := -2
def q11EdgeS000G031082E2LogDown : Rat := ((734513958217 : Rat) / 1099511627776)
def q11EdgeS000G031082E2LogUp : Rat := ((367256979109 : Rat) / 549755813888)
def q11EdgeS000G031082E2LogY : Rat := ((-364997669559 : Rat) / 1834025585993)
theorem q11EdgeS000G031082E2LogK_exact : logRed q11EdgeS000G031082E2LogArgument = q11EdgeS000G031082E2LogK := by
  have hBridge1 : q11EdgeS000G031082E2LogArgument = N3.frac (4180106067693652489878139416814500508584401) (25029205641900528618149519113985010025000000) := rfl
  have hInt2 : (25029205641900528618149519113985010025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6472988390518947486086148181460165394224399 : Int) * 4180106067693652489878139416814500508584401 + (1081048213612593863826223895261287176684593 : Int) * 25029205641900528618149519113985010025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G031082E2LogArgument.num = (4180106067693652489878139416814500508584401 : Int) ∧ q11EdgeS000G031082E2LogArgument.den = (25029205641900528618149519113985010025000000 : Nat) := N3.canonical hInt2 (-6472988390518947486086148181460165394224399) (1081048213612593863826223895261287176684593) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4180106067693652489878139416814500508584401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4180106067693652489878139416814500508584401 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4180106067693652489878139416814500508584401 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25029205641900528618149519113985010025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25029205641900528618149519113985010025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25029205641900528618149519113985010025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3128650705237566077268689889248126253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4180106067693652489878139416814500508584401 : Int) * 8 * (3128650705237566077268689889248126253125000 : Int) = (4180106067693652489878139416814500508584401 : Int) * 25029205641900528618149519113985010025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G031082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4180106067693652489878139416814500508584401) (3128650705237566077268689889248126253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (3128650705237566077268689889248126253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3128650705237566077268689889248126253124999 rfl
  have hInt42 : (4 : Int) * 3128650705237566077268689889248126253125000 < (4180106067693652489878139416814500508584401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25715382130693160559658693450996513253202 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G031082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G031082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G031082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4180106067693652489878139416814500508584401 : Int) - (Nat.log2 25029205641900528618149519113985010025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS000G031082E2LogArgument (-3) he hBridge43
theorem q11EdgeS000G031082E2LogDown_exact : rdn (q11EdgeS000G031082E2LogArgument / pow2z q11EdgeS000G031082E2LogK) = q11EdgeS000G031082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G031082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G031082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G031082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G031082E2LogArgument = N3.frac (4180106067693652489878139416814500508584401) (25029205641900528618149519113985010025000000) := rfl
  have hInt11 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6257301410475132154537379778496252506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4180106067693652489878139416814500508584401 : Int) * 4 * (6257301410475132154537379778496252506250000 : Int) = (4180106067693652489878139416814500508584401 : Int) * 25029205641900528618149519113985010025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G031082E2LogArgument / pow2z q11EdgeS000G031082E2LogK) = N3.frac (4180106067693652489878139416814500508584401) (6257301410475132154537379778496252506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6257301410475132154537379778496252506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (734513958217 : Int) * 6257301410475132154537379778496252506250000 ≤ (4180106067693652489878139416814500508584401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1275909773366276472921670367220573635672176 rfl
  have hInt19 : (4180106067693652489878139416814500508584401 : Int) * 1099511627776 < ((734513958217 : Int)+1) * 6257301410475132154537379778496252506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4981391637108855681615709411275678870577823 rfl
  have hBridge20 : (rdn (q11EdgeS000G031082E2LogArgument / pow2z q11EdgeS000G031082E2LogK)) = N3.frac (734513958217) 1099511627776 := root129_rdn_cert (734513958217 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G031082E2LogDown = N3.frac (734513958217) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (734513958217 : Int) * 1099511627776 = (734513958217 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G031082E2LogArgument / pow2z q11EdgeS000G031082E2LogK)) = q11EdgeS000G031082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G031082E2LogUp_exact : rup (q11EdgeS000G031082E2LogArgument / pow2z q11EdgeS000G031082E2LogK) = q11EdgeS000G031082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G031082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G031082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G031082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G031082E2LogArgument = N3.frac (4180106067693652489878139416814500508584401) (25029205641900528618149519113985010025000000) := rfl
  have hInt18 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6257301410475132154537379778496252506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4180106067693652489878139416814500508584401 : Int) * 4 * (6257301410475132154537379778496252506250000 : Int) = (4180106067693652489878139416814500508584401 : Int) * 25029205641900528618149519113985010025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G031082E2LogArgument / pow2z q11EdgeS000G031082E2LogK) = N3.frac (4180106067693652489878139416814500508584401) (6257301410475132154537379778496252506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6257301410475132154537379778496252506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((734513958218 : Int)-1) * 6257301410475132154537379778496252506250000 < (4180106067693652489878139416814500508584401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1275909773366276472921670367220573635672175 rfl
  have hInt26 : (4180106067693652489878139416814500508584401 : Int) * 1099511627776 ≤ (734513958218 : Int) * 6257301410475132154537379778496252506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4981391637108855681615709411275678870577824 rfl
  have hBridge27 : (rup (q11EdgeS000G031082E2LogArgument / pow2z q11EdgeS000G031082E2LogK)) = N3.frac (734513958218) 1099511627776 := root129_rup_cert (734513958218 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G031082E2LogUp = N3.frac (367256979109) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (734513958218 : Int) * 549755813888 = (367256979109 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G031082E2LogArgument / pow2z q11EdgeS000G031082E2LogK)) = q11EdgeS000G031082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G031082E2LogY_exact : logCoordinate q11EdgeS000G031082E2LogDown = q11EdgeS000G031082E2LogY := by
  have hBridge1 : q11EdgeS000G031082E2LogDown = N3.frac (734513958217) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((734513958217 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364997669559 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G031082E2LogDown - (1 : Rat)) = N3.frac (-364997669559) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((734513958217 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834025585993 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G031082E2LogDown + (1 : Rat)) = N3.frac (1834025585993) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364997669559 : Int) * 1099511627776 * (1834025585993 : Int) = (-364997669559 : Int) * 1099511627776 * (1834025585993 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G031082E2LogDown - (1 : Rat)) / (q11EdgeS000G031082E2LogDown + (1 : Rat))) = N3.frac (-364997669559) (1834025585993) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G031082E2LogDown = ((q11EdgeS000G031082E2LogDown - (1 : Rat)) / (q11EdgeS000G031082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G031082E2LogDown = N3.frac (-364997669559) (1834025585993) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G031082E2LogY = N3.frac (-364997669559) (1834025585993) := rfl
  have hInt23 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364997669559 : Int) * 1834025585993 = (-364997669559 : Int) * 1834025585993 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G031082E2LogDown = q11EdgeS000G031082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G031082E2LogH0 : Rat := ((168015427705289188118190141571775206231014234668810526361482023002195459744394139369908233766574926640619517887304062706454988 : Rat) / 165773318163384391161232365924883679402211683532034052408179992567524647292531952673654781125707006836028805685947957950270865)
def q11EdgeS000G031082E2LogH1 : Rat := ((50489131309120633391078382130154529739847960367403518823839915995145019848262996850534694037089658849 : Rat) / 147851285554818822179188753533623908031481847155068985068458997135302861627329727097880615714148825155)
def q11EdgeS000G031082E2LogH2 : Rat := ((3015912553136785009653097337282792409900690486438064212506143532016962596448 : Rat) / 14651870452710338738978141347617646038189484770217411905833392411436731674865)
def q11EdgeS000G031082E2LogH3 : Rat := ((128413668443572238229853478991986997614284502348695 : Rat) / 871188804172055817931650322832014679518663640800877)
def q11EdgeS000G031082E2LogH4 : Rat := ((38199158039898146013046868 : Rat) / 333001335157619736741808851)
def q11EdgeS000G031082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082E2LogP1 : Rat := ((133223298783500955254481 : Rat) / 3363649850076967037796049)
def q11EdgeS000G031082E2LogP2 : Rat := ((17748447338757967104178523081360238123470579361 : Rat) / 11314140313922802830281173023792398435307320010401)
def q11EdgeS000G031082E2LogP3 : Rat := ((2364506702754585045594890792864856800247825789477394179645706261366641 : Rat) / 38056806370676204516826341162643236462829830571993277677489330938796705649)
def q11EdgeS000G031082E2LogP4 : Rat := ((315007382936664764709472267451296127545098461795089515171439705074363066862679803740999168321 : Rat) / 128009771043133179375920998730410309983966967233825961098232897952643170240112317833662870748180801)
def q11EdgeS000G031082E2LogP5 : Rat := ((41966322695979990518080848791226929568323804827728565635648084021540155577865673063036114727547782827522455908496401 : Rat) / 430580047177621795223980171233464102343406970213075460800467513162401681279303773178324106820018199574100793989475215455249)
def q11EdgeS000G031082E2LogP6 : Rat := ((5590891947371359599645588304409538785674441030797980458026055953406331551838673302439325135327692516148052910667008572333562899613027622881 : Rat) / 1448320511135140945627216197633125000420632062379630397948987882684955581072497865353006981981702362457134219604841077850246660035704877415148511201)
theorem q11EdgeS000G031082E2LogH6_exact : hsum (q11EdgeS000G031082E2LogY ^ 2) 6 0 = q11EdgeS000G031082E2LogH6 := by
  have hBridge1 : q11EdgeS000G031082E2LogY = N3.frac (-364997669559) (1834025585993) := rfl
  have hInt2 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364997669559 : Int) * (-364997669559 : Int) * (3363649850076967037796049 : Int) = (133223298783500955254481 : Int) * 1834025585993 * 1834025585993 := rfl
  have hBridge6 : (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) = N3.frac (133223298783500955254481) (3363649850076967037796049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E2LogY ^ 2) = (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) := pow_two q11EdgeS000G031082E2LogY
  have hBridge8 : (q11EdgeS000G031082E2LogY ^ 2) = N3.frac (133223298783500955254481) (3363649850076967037796049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G031082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G031082E2LogH5_exact : hsum (q11EdgeS000G031082E2LogY ^ 2) 5 1 = q11EdgeS000G031082E2LogH5 := by
  have hBridge1 : q11EdgeS000G031082E2LogY = N3.frac (-364997669559) (1834025585993) := rfl
  have hInt2 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364997669559 : Int) * (-364997669559 : Int) * (3363649850076967037796049 : Int) = (133223298783500955254481 : Int) * 1834025585993 * 1834025585993 := rfl
  have hBridge6 : (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) = N3.frac (133223298783500955254481) (3363649850076967037796049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E2LogY ^ 2) = (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) := pow_two q11EdgeS000G031082E2LogY
  have hBridge8 : (q11EdgeS000G031082E2LogY ^ 2) = N3.frac (133223298783500955254481) (3363649850076967037796049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133223298783500955254481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3363649850076967037796049 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G031082E2LogY ^ 2) * q11EdgeS000G031082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082E2LogY ^ 2) * q11EdgeS000G031082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082E2LogY ^ 2) * q11EdgeS000G031082E2LogH6)) = q11EdgeS000G031082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082E2LogY ^ 2) 5 0 q11EdgeS000G031082E2LogH6 q11EdgeS000G031082E2LogH5 q11EdgeS000G031082E2LogH6_exact hBridge32
theorem q11EdgeS000G031082E2LogH4_exact : hsum (q11EdgeS000G031082E2LogY ^ 2) 4 2 = q11EdgeS000G031082E2LogH4 := by
  have hBridge1 : q11EdgeS000G031082E2LogY = N3.frac (-364997669559) (1834025585993) := rfl
  have hInt2 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364997669559 : Int) * (-364997669559 : Int) * (3363649850076967037796049 : Int) = (133223298783500955254481 : Int) * 1834025585993 * 1834025585993 := rfl
  have hBridge6 : (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) = N3.frac (133223298783500955254481) (3363649850076967037796049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E2LogY ^ 2) = (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) := pow_two q11EdgeS000G031082E2LogY
  have hBridge8 : (q11EdgeS000G031082E2LogY ^ 2) = N3.frac (133223298783500955254481) (3363649850076967037796049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082E2LogH4 = N3.frac (38199158039898146013046868) (333001335157619736741808851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37000148350846637415756539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133223298783500955254481 : Int) * (1 : Int) * (37000148350846637415756539 : Int) = (133223298783500955254481 : Int) * 3363649850076967037796049 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G031082E2LogY ^ 2) * q11EdgeS000G031082E2LogH5) = N3.frac (133223298783500955254481) (37000148350846637415756539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37000148350846637415756539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (333001335157619736741808851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37000148350846637415756539 + (133223298783500955254481 : Int) * 9) * (333001335157619736741808851 : Int) = (38199158039898146013046868 : Int) * 9 * 37000148350846637415756539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082E2LogY ^ 2) * q11EdgeS000G031082E2LogH5)) = N3.frac (38199158039898146013046868) (333001335157619736741808851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333001335157619736741808851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333001335157619736741808851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38199158039898146013046868 : Int) * 333001335157619736741808851 = (38199158039898146013046868 : Int) * 333001335157619736741808851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082E2LogY ^ 2) * q11EdgeS000G031082E2LogH5)) = q11EdgeS000G031082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082E2LogY ^ 2) 4 1 q11EdgeS000G031082E2LogH5 q11EdgeS000G031082E2LogH4 q11EdgeS000G031082E2LogH5_exact hBridge32
theorem q11EdgeS000G031082E2LogH3_exact : hsum (q11EdgeS000G031082E2LogY ^ 2) 3 3 = q11EdgeS000G031082E2LogH3 := by
  have hBridge1 : q11EdgeS000G031082E2LogY = N3.frac (-364997669559) (1834025585993) := rfl
  have hInt2 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364997669559 : Int) * (-364997669559 : Int) * (3363649850076967037796049 : Int) = (133223298783500955254481 : Int) * 1834025585993 * 1834025585993 := rfl
  have hBridge6 : (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) = N3.frac (133223298783500955254481) (3363649850076967037796049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E2LogY ^ 2) = (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) := pow_two q11EdgeS000G031082E2LogY
  have hBridge8 : (q11EdgeS000G031082E2LogY ^ 2) = N3.frac (133223298783500955254481) (3363649850076967037796049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082E2LogH3 = N3.frac (128413668443572238229853478991986997614284502348695) (871188804172055817931650322832014679518663640800877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082E2LogH4 = N3.frac (38199158039898146013046868) (333001335157619736741808851) := rfl
  have hInt19 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333001335157619736741808851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124455543453150831133092903261716382788380520114411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133223298783500955254481 : Int) * (38199158039898146013046868 : Int) * (124455543453150831133092903261716382788380520114411 : Int) = (565446427203058156680082247181516403700568890612 : Int) * 3363649850076967037796049 * 333001335157619736741808851 := rfl
  have hBridge23 : ((q11EdgeS000G031082E2LogY ^ 2) * q11EdgeS000G031082E2LogH4) = N3.frac (565446427203058156680082247181516403700568890612) (124455543453150831133092903261716382788380520114411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124455543453150831133092903261716382788380520114411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (871188804172055817931650322832014679518663640800877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124455543453150831133092903261716382788380520114411 + (565446427203058156680082247181516403700568890612 : Int) * 7) * (871188804172055817931650322832014679518663640800877 : Int) = (128413668443572238229853478991986997614284502348695 : Int) * 7 * 124455543453150831133092903261716382788380520114411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082E2LogY ^ 2) * q11EdgeS000G031082E2LogH4)) = N3.frac (128413668443572238229853478991986997614284502348695) (871188804172055817931650322832014679518663640800877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (871188804172055817931650322832014679518663640800877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (871188804172055817931650322832014679518663640800877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128413668443572238229853478991986997614284502348695 : Int) * 871188804172055817931650322832014679518663640800877 = (128413668443572238229853478991986997614284502348695 : Int) * 871188804172055817931650322832014679518663640800877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082E2LogY ^ 2) * q11EdgeS000G031082E2LogH4)) = q11EdgeS000G031082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082E2LogY ^ 2) 3 2 q11EdgeS000G031082E2LogH4 q11EdgeS000G031082E2LogH3 q11EdgeS000G031082E2LogH4_exact hBridge32
theorem q11EdgeS000G031082E2LogH2_exact : hsum (q11EdgeS000G031082E2LogY ^ 2) 2 4 = q11EdgeS000G031082E2LogH2 := by
  have hBridge1 : q11EdgeS000G031082E2LogY = N3.frac (-364997669559) (1834025585993) := rfl
  have hInt2 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364997669559 : Int) * (-364997669559 : Int) * (3363649850076967037796049 : Int) = (133223298783500955254481 : Int) * 1834025585993 * 1834025585993 := rfl
  have hBridge6 : (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) = N3.frac (133223298783500955254481) (3363649850076967037796049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E2LogY ^ 2) = (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) := pow_two q11EdgeS000G031082E2LogY
  have hBridge8 : (q11EdgeS000G031082E2LogY ^ 2) = N3.frac (133223298783500955254481) (3363649850076967037796049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082E2LogH2 = N3.frac (3015912553136785009653097337282792409900690486438064212506143532016962596448) (14651870452710338738978141347617646038189484770217411905833392411436731674865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082E2LogH3 = N3.frac (128413668443572238229853478991986997614284502348695) (871188804172055817931650322832014679518663640800877) := rfl
  have hInt19 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (871188804172055817931650322832014679518663640800877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2930374090542067747795628269523529207637896954043482381166678482287346334973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133223298783500955254481 : Int) * (128413668443572238229853478991986997614284502348695 : Int) * (2930374090542067747795628269523529207637896954043482381166678482287346334973 : Int) = (17107692518943452371493813551852640452558706478916366267893009945923252295 : Int) * 3363649850076967037796049 * 871188804172055817931650322832014679518663640800877 := rfl
  have hBridge23 : ((q11EdgeS000G031082E2LogY ^ 2) * q11EdgeS000G031082E2LogH3) = N3.frac (17107692518943452371493813551852640452558706478916366267893009945923252295) (2930374090542067747795628269523529207637896954043482381166678482287346334973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2930374090542067747795628269523529207637896954043482381166678482287346334973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14651870452710338738978141347617646038189484770217411905833392411436731674865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2930374090542067747795628269523529207637896954043482381166678482287346334973 + (17107692518943452371493813551852640452558706478916366267893009945923252295 : Int) * 5) * (14651870452710338738978141347617646038189484770217411905833392411436731674865 : Int) = (3015912553136785009653097337282792409900690486438064212506143532016962596448 : Int) * 5 * 2930374090542067747795628269523529207637896954043482381166678482287346334973 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082E2LogY ^ 2) * q11EdgeS000G031082E2LogH3)) = N3.frac (3015912553136785009653097337282792409900690486438064212506143532016962596448) (14651870452710338738978141347617646038189484770217411905833392411436731674865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14651870452710338738978141347617646038189484770217411905833392411436731674865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14651870452710338738978141347617646038189484770217411905833392411436731674865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3015912553136785009653097337282792409900690486438064212506143532016962596448 : Int) * 14651870452710338738978141347617646038189484770217411905833392411436731674865 = (3015912553136785009653097337282792409900690486438064212506143532016962596448 : Int) * 14651870452710338738978141347617646038189484770217411905833392411436731674865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082E2LogY ^ 2) * q11EdgeS000G031082E2LogH3)) = q11EdgeS000G031082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082E2LogY ^ 2) 2 3 q11EdgeS000G031082E2LogH3 q11EdgeS000G031082E2LogH2 q11EdgeS000G031082E2LogH3_exact hBridge32
theorem q11EdgeS000G031082E2LogH1_exact : hsum (q11EdgeS000G031082E2LogY ^ 2) 1 5 = q11EdgeS000G031082E2LogH1 := by
  have hBridge1 : q11EdgeS000G031082E2LogY = N3.frac (-364997669559) (1834025585993) := rfl
  have hInt2 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364997669559 : Int) * (-364997669559 : Int) * (3363649850076967037796049 : Int) = (133223298783500955254481 : Int) * 1834025585993 * 1834025585993 := rfl
  have hBridge6 : (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) = N3.frac (133223298783500955254481) (3363649850076967037796049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E2LogY ^ 2) = (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) := pow_two q11EdgeS000G031082E2LogY
  have hBridge8 : (q11EdgeS000G031082E2LogY ^ 2) = N3.frac (133223298783500955254481) (3363649850076967037796049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082E2LogH1 = N3.frac (50489131309120633391078382130154529739847960367403518823839915995145019848262996850534694037089658849) (147851285554818822179188753533623908031481847155068985068458997135302861627329727097880615714148825155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082E2LogH2 = N3.frac (3015912553136785009653097337282792409900690486438064212506143532016962596448) (14651870452710338738978141347617646038189484770217411905833392411436731674865) := rfl
  have hInt19 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14651870452710338738978141347617646038189484770217411905833392411436731674865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49283761851606274059729584511207969343827282385022995022819665711767620542443242365960205238049608385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133223298783500955254481 : Int) * (3015912553136785009653097337282792409900690486438064212506143532016962596448 : Int) * (49283761851606274059729584511207969343827282385022995022819665711767620542443242365960205238049608385 : Int) = (401789819171453110449599206315520132006892660793507933673416761125799768606584828191496266346683488 : Int) * 3363649850076967037796049 * 14651870452710338738978141347617646038189484770217411905833392411436731674865 := rfl
  have hBridge23 : ((q11EdgeS000G031082E2LogY ^ 2) * q11EdgeS000G031082E2LogH2) = N3.frac (401789819171453110449599206315520132006892660793507933673416761125799768606584828191496266346683488) (49283761851606274059729584511207969343827282385022995022819665711767620542443242365960205238049608385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49283761851606274059729584511207969343827282385022995022819665711767620542443242365960205238049608385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (147851285554818822179188753533623908031481847155068985068458997135302861627329727097880615714148825155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49283761851606274059729584511207969343827282385022995022819665711767620542443242365960205238049608385 + (401789819171453110449599206315520132006892660793507933673416761125799768606584828191496266346683488 : Int) * 3) * (147851285554818822179188753533623908031481847155068985068458997135302861627329727097880615714148825155 : Int) = (50489131309120633391078382130154529739847960367403518823839915995145019848262996850534694037089658849 : Int) * 3 * 49283761851606274059729584511207969343827282385022995022819665711767620542443242365960205238049608385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082E2LogY ^ 2) * q11EdgeS000G031082E2LogH2)) = N3.frac (50489131309120633391078382130154529739847960367403518823839915995145019848262996850534694037089658849) (147851285554818822179188753533623908031481847155068985068458997135302861627329727097880615714148825155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (147851285554818822179188753533623908031481847155068985068458997135302861627329727097880615714148825155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (147851285554818822179188753533623908031481847155068985068458997135302861627329727097880615714148825155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50489131309120633391078382130154529739847960367403518823839915995145019848262996850534694037089658849 : Int) * 147851285554818822179188753533623908031481847155068985068458997135302861627329727097880615714148825155 = (50489131309120633391078382130154529739847960367403518823839915995145019848262996850534694037089658849 : Int) * 147851285554818822179188753533623908031481847155068985068458997135302861627329727097880615714148825155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082E2LogY ^ 2) * q11EdgeS000G031082E2LogH2)) = q11EdgeS000G031082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082E2LogY ^ 2) 1 4 q11EdgeS000G031082E2LogH2 q11EdgeS000G031082E2LogH1 q11EdgeS000G031082E2LogH2_exact hBridge32
theorem q11EdgeS000G031082E2LogH0_exact : hsum (q11EdgeS000G031082E2LogY ^ 2) 0 6 = q11EdgeS000G031082E2LogH0 := by
  have hBridge1 : q11EdgeS000G031082E2LogY = N3.frac (-364997669559) (1834025585993) := rfl
  have hInt2 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364997669559 : Int) * (-364997669559 : Int) * (3363649850076967037796049 : Int) = (133223298783500955254481 : Int) * 1834025585993 * 1834025585993 := rfl
  have hBridge6 : (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) = N3.frac (133223298783500955254481) (3363649850076967037796049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E2LogY ^ 2) = (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) := pow_two q11EdgeS000G031082E2LogY
  have hBridge8 : (q11EdgeS000G031082E2LogY ^ 2) = N3.frac (133223298783500955254481) (3363649850076967037796049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082E2LogH0 = N3.frac (168015427705289188118190141571775206231014234668810526361482023002195459744394139369908233766574926640619517887304062706454988) (165773318163384391161232365924883679402211683532034052408179992567524647292531952673654781125707006836028805685947957950270865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082E2LogH1 = N3.frac (50489131309120633391078382130154529739847960367403518823839915995145019848262996850534694037089658849) (147851285554818822179188753533623908031481847155068985068458997135302861627329727097880615714148825155) := rfl
  have hInt19 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (147851285554818822179188753533623908031481847155068985068458997135302861627329727097880615714148825155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165773318163384391161232365924883679402211683532034052408179992567524647292531952673654781125707006836028805685947957950270865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133223298783500955254481 : Int) * (50489131309120633391078382130154529739847960367403518823839915995145019848262996850534694037089658849 : Int) * (165773318163384391161232365924883679402211683532034052408179992567524647292531952673654781125707006836028805685947957950270865 : Int) = (2242109541904796956957775646891526828802551136776473953302030434670812451862186696253452640867919804590712201356104756184123 : Int) * 3363649850076967037796049 * 147851285554818822179188753533623908031481847155068985068458997135302861627329727097880615714148825155 := rfl
  have hBridge23 : ((q11EdgeS000G031082E2LogY ^ 2) * q11EdgeS000G031082E2LogH1) = N3.frac (2242109541904796956957775646891526828802551136776473953302030434670812451862186696253452640867919804590712201356104756184123) (165773318163384391161232365924883679402211683532034052408179992567524647292531952673654781125707006836028805685947957950270865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165773318163384391161232365924883679402211683532034052408179992567524647292531952673654781125707006836028805685947957950270865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (165773318163384391161232365924883679402211683532034052408179992567524647292531952673654781125707006836028805685947957950270865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165773318163384391161232365924883679402211683532034052408179992567524647292531952673654781125707006836028805685947957950270865 + (2242109541904796956957775646891526828802551136776473953302030434670812451862186696253452640867919804590712201356104756184123 : Int) * 1) * (165773318163384391161232365924883679402211683532034052408179992567524647292531952673654781125707006836028805685947957950270865 : Int) = (168015427705289188118190141571775206231014234668810526361482023002195459744394139369908233766574926640619517887304062706454988 : Int) * 1 * 165773318163384391161232365924883679402211683532034052408179992567524647292531952673654781125707006836028805685947957950270865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082E2LogY ^ 2) * q11EdgeS000G031082E2LogH1)) = N3.frac (168015427705289188118190141571775206231014234668810526361482023002195459744394139369908233766574926640619517887304062706454988) (165773318163384391161232365924883679402211683532034052408179992567524647292531952673654781125707006836028805685947957950270865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (165773318163384391161232365924883679402211683532034052408179992567524647292531952673654781125707006836028805685947957950270865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (165773318163384391161232365924883679402211683532034052408179992567524647292531952673654781125707006836028805685947957950270865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168015427705289188118190141571775206231014234668810526361482023002195459744394139369908233766574926640619517887304062706454988 : Int) * 165773318163384391161232365924883679402211683532034052408179992567524647292531952673654781125707006836028805685947957950270865 = (168015427705289188118190141571775206231014234668810526361482023002195459744394139369908233766574926640619517887304062706454988 : Int) * 165773318163384391161232365924883679402211683532034052408179992567524647292531952673654781125707006836028805685947957950270865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082E2LogY ^ 2) * q11EdgeS000G031082E2LogH1)) = q11EdgeS000G031082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082E2LogY ^ 2) 0 5 q11EdgeS000G031082E2LogH1 q11EdgeS000G031082E2LogH0 q11EdgeS000G031082E2LogH1_exact hBridge32
theorem q11EdgeS000G031082E2LogP0_exact : (q11EdgeS000G031082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G031082E2LogP0 := by
  have hBridge1 : q11EdgeS000G031082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G031082E2LogP1_exact : (q11EdgeS000G031082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G031082E2LogP1 := by
  have hBridge1 : q11EdgeS000G031082E2LogP1 = N3.frac (133223298783500955254481) (3363649850076967037796049) := rfl
  have hBridge2 : q11EdgeS000G031082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082E2LogY = N3.frac (-364997669559) (1834025585993) := rfl
  have hInt4 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364997669559 : Int) * (-364997669559 : Int) * (3363649850076967037796049 : Int) = (133223298783500955254481 : Int) * 1834025585993 * 1834025585993 := rfl
  have hBridge8 : (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) = N3.frac (133223298783500955254481) (3363649850076967037796049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E2LogY ^ 2) = (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) := pow_two q11EdgeS000G031082E2LogY
  have hBridge10 : (q11EdgeS000G031082E2LogY ^ 2) = N3.frac (133223298783500955254481) (3363649850076967037796049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133223298783500955254481 : Int) * (3363649850076967037796049 : Int) = (133223298783500955254481 : Int) * 1 * 3363649850076967037796049 := rfl
  have hBridge15 : (q11EdgeS000G031082E2LogP0 * (q11EdgeS000G031082E2LogY ^ 2)) = N3.frac (133223298783500955254481) (3363649850076967037796049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133223298783500955254481 : Int) * 3363649850076967037796049 = (133223298783500955254481 : Int) * 3363649850076967037796049 := rfl
  have hBridge19 : (q11EdgeS000G031082E2LogP0 * (q11EdgeS000G031082E2LogY ^ 2)) = q11EdgeS000G031082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E2LogY ^ 2) 0 q11EdgeS000G031082E2LogP0 q11EdgeS000G031082E2LogP1 q11EdgeS000G031082E2LogP0_exact hBridge19
theorem q11EdgeS000G031082E2LogP2_exact : (q11EdgeS000G031082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G031082E2LogP2 := by
  have hBridge1 : q11EdgeS000G031082E2LogP2 = N3.frac (17748447338757967104178523081360238123470579361) (11314140313922802830281173023792398435307320010401) := rfl
  have hBridge2 : q11EdgeS000G031082E2LogP1 = N3.frac (133223298783500955254481) (3363649850076967037796049) := rfl
  have hBridge3 : q11EdgeS000G031082E2LogY = N3.frac (-364997669559) (1834025585993) := rfl
  have hInt4 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364997669559 : Int) * (-364997669559 : Int) * (3363649850076967037796049 : Int) = (133223298783500955254481 : Int) * 1834025585993 * 1834025585993 := rfl
  have hBridge8 : (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) = N3.frac (133223298783500955254481) (3363649850076967037796049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E2LogY ^ 2) = (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) := pow_two q11EdgeS000G031082E2LogY
  have hBridge10 : (q11EdgeS000G031082E2LogY ^ 2) = N3.frac (133223298783500955254481) (3363649850076967037796049) := hBridge9.trans hBridge8
  have hInt11 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11314140313922802830281173023792398435307320010401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133223298783500955254481 : Int) * (133223298783500955254481 : Int) * (11314140313922802830281173023792398435307320010401 : Int) = (17748447338757967104178523081360238123470579361 : Int) * 3363649850076967037796049 * 3363649850076967037796049 := rfl
  have hBridge15 : (q11EdgeS000G031082E2LogP1 * (q11EdgeS000G031082E2LogY ^ 2)) = N3.frac (17748447338757967104178523081360238123470579361) (11314140313922802830281173023792398435307320010401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11314140313922802830281173023792398435307320010401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11314140313922802830281173023792398435307320010401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17748447338757967104178523081360238123470579361 : Int) * 11314140313922802830281173023792398435307320010401 = (17748447338757967104178523081360238123470579361 : Int) * 11314140313922802830281173023792398435307320010401 := rfl
  have hBridge19 : (q11EdgeS000G031082E2LogP1 * (q11EdgeS000G031082E2LogY ^ 2)) = q11EdgeS000G031082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E2LogY ^ 2) 1 q11EdgeS000G031082E2LogP1 q11EdgeS000G031082E2LogP2 q11EdgeS000G031082E2LogP1_exact hBridge19
theorem q11EdgeS000G031082E2LogP3_exact : (q11EdgeS000G031082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G031082E2LogP3 := by
  have hBridge1 : q11EdgeS000G031082E2LogP3 = N3.frac (2364506702754585045594890792864856800247825789477394179645706261366641) (38056806370676204516826341162643236462829830571993277677489330938796705649) := rfl
  have hBridge2 : q11EdgeS000G031082E2LogP2 = N3.frac (17748447338757967104178523081360238123470579361) (11314140313922802830281173023792398435307320010401) := rfl
  have hBridge3 : q11EdgeS000G031082E2LogY = N3.frac (-364997669559) (1834025585993) := rfl
  have hInt4 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364997669559 : Int) * (-364997669559 : Int) * (3363649850076967037796049 : Int) = (133223298783500955254481 : Int) * 1834025585993 * 1834025585993 := rfl
  have hBridge8 : (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) = N3.frac (133223298783500955254481) (3363649850076967037796049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E2LogY ^ 2) = (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) := pow_two q11EdgeS000G031082E2LogY
  have hBridge10 : (q11EdgeS000G031082E2LogY ^ 2) = N3.frac (133223298783500955254481) (3363649850076967037796049) := hBridge9.trans hBridge8
  have hInt11 : (11314140313922802830281173023792398435307320010401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38056806370676204516826341162643236462829830571993277677489330938796705649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17748447338757967104178523081360238123470579361 : Int) * (133223298783500955254481 : Int) * (38056806370676204516826341162643236462829830571993277677489330938796705649 : Int) = (2364506702754585045594890792864856800247825789477394179645706261366641 : Int) * 11314140313922802830281173023792398435307320010401 * 3363649850076967037796049 := rfl
  have hBridge15 : (q11EdgeS000G031082E2LogP2 * (q11EdgeS000G031082E2LogY ^ 2)) = N3.frac (2364506702754585045594890792864856800247825789477394179645706261366641) (38056806370676204516826341162643236462829830571993277677489330938796705649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38056806370676204516826341162643236462829830571993277677489330938796705649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38056806370676204516826341162643236462829830571993277677489330938796705649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2364506702754585045594890792864856800247825789477394179645706261366641 : Int) * 38056806370676204516826341162643236462829830571993277677489330938796705649 = (2364506702754585045594890792864856800247825789477394179645706261366641 : Int) * 38056806370676204516826341162643236462829830571993277677489330938796705649 := rfl
  have hBridge19 : (q11EdgeS000G031082E2LogP2 * (q11EdgeS000G031082E2LogY ^ 2)) = q11EdgeS000G031082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E2LogY ^ 2) 2 q11EdgeS000G031082E2LogP2 q11EdgeS000G031082E2LogP3 q11EdgeS000G031082E2LogP2_exact hBridge19
theorem q11EdgeS000G031082E2LogP4_exact : (q11EdgeS000G031082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G031082E2LogP4 := by
  have hBridge1 : q11EdgeS000G031082E2LogP4 = N3.frac (315007382936664764709472267451296127545098461795089515171439705074363066862679803740999168321) (128009771043133179375920998730410309983966967233825961098232897952643170240112317833662870748180801) := rfl
  have hBridge2 : q11EdgeS000G031082E2LogP3 = N3.frac (2364506702754585045594890792864856800247825789477394179645706261366641) (38056806370676204516826341162643236462829830571993277677489330938796705649) := rfl
  have hBridge3 : q11EdgeS000G031082E2LogY = N3.frac (-364997669559) (1834025585993) := rfl
  have hInt4 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364997669559 : Int) * (-364997669559 : Int) * (3363649850076967037796049 : Int) = (133223298783500955254481 : Int) * 1834025585993 * 1834025585993 := rfl
  have hBridge8 : (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) = N3.frac (133223298783500955254481) (3363649850076967037796049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E2LogY ^ 2) = (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) := pow_two q11EdgeS000G031082E2LogY
  have hBridge10 : (q11EdgeS000G031082E2LogY ^ 2) = N3.frac (133223298783500955254481) (3363649850076967037796049) := hBridge9.trans hBridge8
  have hInt11 : (38056806370676204516826341162643236462829830571993277677489330938796705649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128009771043133179375920998730410309983966967233825961098232897952643170240112317833662870748180801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2364506702754585045594890792864856800247825789477394179645706261366641 : Int) * (133223298783500955254481 : Int) * (128009771043133179375920998730410309983966967233825961098232897952643170240112317833662870748180801 : Int) = (315007382936664764709472267451296127545098461795089515171439705074363066862679803740999168321 : Int) * 38056806370676204516826341162643236462829830571993277677489330938796705649 * 3363649850076967037796049 := rfl
  have hBridge15 : (q11EdgeS000G031082E2LogP3 * (q11EdgeS000G031082E2LogY ^ 2)) = N3.frac (315007382936664764709472267451296127545098461795089515171439705074363066862679803740999168321) (128009771043133179375920998730410309983966967233825961098232897952643170240112317833662870748180801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128009771043133179375920998730410309983966967233825961098232897952643170240112317833662870748180801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128009771043133179375920998730410309983966967233825961098232897952643170240112317833662870748180801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (315007382936664764709472267451296127545098461795089515171439705074363066862679803740999168321 : Int) * 128009771043133179375920998730410309983966967233825961098232897952643170240112317833662870748180801 = (315007382936664764709472267451296127545098461795089515171439705074363066862679803740999168321 : Int) * 128009771043133179375920998730410309983966967233825961098232897952643170240112317833662870748180801 := rfl
  have hBridge19 : (q11EdgeS000G031082E2LogP3 * (q11EdgeS000G031082E2LogY ^ 2)) = q11EdgeS000G031082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E2LogY ^ 2) 3 q11EdgeS000G031082E2LogP3 q11EdgeS000G031082E2LogP4 q11EdgeS000G031082E2LogP3_exact hBridge19
theorem q11EdgeS000G031082E2LogP5_exact : (q11EdgeS000G031082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G031082E2LogP5 := by
  have hBridge1 : q11EdgeS000G031082E2LogP5 = N3.frac (41966322695979990518080848791226929568323804827728565635648084021540155577865673063036114727547782827522455908496401) (430580047177621795223980171233464102343406970213075460800467513162401681279303773178324106820018199574100793989475215455249) := rfl
  have hBridge2 : q11EdgeS000G031082E2LogP4 = N3.frac (315007382936664764709472267451296127545098461795089515171439705074363066862679803740999168321) (128009771043133179375920998730410309983966967233825961098232897952643170240112317833662870748180801) := rfl
  have hBridge3 : q11EdgeS000G031082E2LogY = N3.frac (-364997669559) (1834025585993) := rfl
  have hInt4 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364997669559 : Int) * (-364997669559 : Int) * (3363649850076967037796049 : Int) = (133223298783500955254481 : Int) * 1834025585993 * 1834025585993 := rfl
  have hBridge8 : (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) = N3.frac (133223298783500955254481) (3363649850076967037796049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E2LogY ^ 2) = (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) := pow_two q11EdgeS000G031082E2LogY
  have hBridge10 : (q11EdgeS000G031082E2LogY ^ 2) = N3.frac (133223298783500955254481) (3363649850076967037796049) := hBridge9.trans hBridge8
  have hInt11 : (128009771043133179375920998730410309983966967233825961098232897952643170240112317833662870748180801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (430580047177621795223980171233464102343406970213075460800467513162401681279303773178324106820018199574100793989475215455249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (315007382936664764709472267451296127545098461795089515171439705074363066862679803740999168321 : Int) * (133223298783500955254481 : Int) * (430580047177621795223980171233464102343406970213075460800467513162401681279303773178324106820018199574100793989475215455249 : Int) = (41966322695979990518080848791226929568323804827728565635648084021540155577865673063036114727547782827522455908496401 : Int) * 128009771043133179375920998730410309983966967233825961098232897952643170240112317833662870748180801 * 3363649850076967037796049 := rfl
  have hBridge15 : (q11EdgeS000G031082E2LogP4 * (q11EdgeS000G031082E2LogY ^ 2)) = N3.frac (41966322695979990518080848791226929568323804827728565635648084021540155577865673063036114727547782827522455908496401) (430580047177621795223980171233464102343406970213075460800467513162401681279303773178324106820018199574100793989475215455249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (430580047177621795223980171233464102343406970213075460800467513162401681279303773178324106820018199574100793989475215455249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (430580047177621795223980171233464102343406970213075460800467513162401681279303773178324106820018199574100793989475215455249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41966322695979990518080848791226929568323804827728565635648084021540155577865673063036114727547782827522455908496401 : Int) * 430580047177621795223980171233464102343406970213075460800467513162401681279303773178324106820018199574100793989475215455249 = (41966322695979990518080848791226929568323804827728565635648084021540155577865673063036114727547782827522455908496401 : Int) * 430580047177621795223980171233464102343406970213075460800467513162401681279303773178324106820018199574100793989475215455249 := rfl
  have hBridge19 : (q11EdgeS000G031082E2LogP4 * (q11EdgeS000G031082E2LogY ^ 2)) = q11EdgeS000G031082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E2LogY ^ 2) 4 q11EdgeS000G031082E2LogP4 q11EdgeS000G031082E2LogP5 q11EdgeS000G031082E2LogP4_exact hBridge19
theorem q11EdgeS000G031082E2LogP6_exact : (q11EdgeS000G031082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G031082E2LogP6 := by
  have hBridge1 : q11EdgeS000G031082E2LogP6 = N3.frac (5590891947371359599645588304409538785674441030797980458026055953406331551838673302439325135327692516148052910667008572333562899613027622881) (1448320511135140945627216197633125000420632062379630397948987882684955581072497865353006981981702362457134219604841077850246660035704877415148511201) := rfl
  have hBridge2 : q11EdgeS000G031082E2LogP5 = N3.frac (41966322695979990518080848791226929568323804827728565635648084021540155577865673063036114727547782827522455908496401) (430580047177621795223980171233464102343406970213075460800467513162401681279303773178324106820018199574100793989475215455249) := rfl
  have hBridge3 : q11EdgeS000G031082E2LogY = N3.frac (-364997669559) (1834025585993) := rfl
  have hInt4 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364997669559 : Int) * (-364997669559 : Int) * (3363649850076967037796049 : Int) = (133223298783500955254481 : Int) * 1834025585993 * 1834025585993 := rfl
  have hBridge8 : (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) = N3.frac (133223298783500955254481) (3363649850076967037796049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E2LogY ^ 2) = (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) := pow_two q11EdgeS000G031082E2LogY
  have hBridge10 : (q11EdgeS000G031082E2LogY ^ 2) = N3.frac (133223298783500955254481) (3363649850076967037796049) := hBridge9.trans hBridge8
  have hInt11 : (430580047177621795223980171233464102343406970213075460800467513162401681279303773178324106820018199574100793989475215455249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1448320511135140945627216197633125000420632062379630397948987882684955581072497865353006981981702362457134219604841077850246660035704877415148511201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41966322695979990518080848791226929568323804827728565635648084021540155577865673063036114727547782827522455908496401 : Int) * (133223298783500955254481 : Int) * (1448320511135140945627216197633125000420632062379630397948987882684955581072497865353006981981702362457134219604841077850246660035704877415148511201 : Int) = (5590891947371359599645588304409538785674441030797980458026055953406331551838673302439325135327692516148052910667008572333562899613027622881 : Int) * 430580047177621795223980171233464102343406970213075460800467513162401681279303773178324106820018199574100793989475215455249 * 3363649850076967037796049 := rfl
  have hBridge15 : (q11EdgeS000G031082E2LogP5 * (q11EdgeS000G031082E2LogY ^ 2)) = N3.frac (5590891947371359599645588304409538785674441030797980458026055953406331551838673302439325135327692516148052910667008572333562899613027622881) (1448320511135140945627216197633125000420632062379630397948987882684955581072497865353006981981702362457134219604841077850246660035704877415148511201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1448320511135140945627216197633125000420632062379630397948987882684955581072497865353006981981702362457134219604841077850246660035704877415148511201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1448320511135140945627216197633125000420632062379630397948987882684955581072497865353006981981702362457134219604841077850246660035704877415148511201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5590891947371359599645588304409538785674441030797980458026055953406331551838673302439325135327692516148052910667008572333562899613027622881 : Int) * 1448320511135140945627216197633125000420632062379630397948987882684955581072497865353006981981702362457134219604841077850246660035704877415148511201 = (5590891947371359599645588304409538785674441030797980458026055953406331551838673302439325135327692516148052910667008572333562899613027622881 : Int) * 1448320511135140945627216197633125000420632062379630397948987882684955581072497865353006981981702362457134219604841077850246660035704877415148511201 := rfl
  have hBridge19 : (q11EdgeS000G031082E2LogP5 * (q11EdgeS000G031082E2LogY ^ 2)) = q11EdgeS000G031082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E2LogY ^ 2) 5 q11EdgeS000G031082E2LogP5 q11EdgeS000G031082E2LogP6 q11EdgeS000G031082E2LogP5_exact hBridge19
def q11EdgeS000G031082E2LogPositive : QI := ⟨((-1967803380743 : Rat) / 1099511627776), ((-1967803377223 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G031082E2LogPositive_exact : logPos q11EdgeS000G031082E2LogArgument q11EdgeS000G031082E2LogK = q11EdgeS000G031082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G031082E2LogArgument q11EdgeS000G031082E2LogK q11EdgeS000G031082E2LogDown q11EdgeS000G031082E2LogUp q11EdgeS000G031082E2LogY q11EdgeS000G031082E2LogH0 q11EdgeS000G031082E2LogP6 q11EdgeS000G031082E2LogPositive
    q11EdgeS000G031082E2LogDown_exact q11EdgeS000G031082E2LogUp_exact q11EdgeS000G031082E2LogY_exact q11EdgeS000G031082E2LogH0_exact q11EdgeS000G031082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082E2LogDown = N3.frac (734513958217) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G031082E2LogUp = N3.frac (367256979109) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G031082E2LogY = N3.frac (-364997669559) (1834025585993) := rfl
  have hBridge7 : q11EdgeS000G031082E2LogH0 = N3.frac (168015427705289188118190141571775206231014234668810526361482023002195459744394139369908233766574926640619517887304062706454988) (165773318163384391161232365924883679402211683532034052408179992567524647292531952673654781125707006836028805685947957950270865) := rfl
  have hBridge8 : q11EdgeS000G031082E2LogP6 = N3.frac (5590891947371359599645588304409538785674441030797980458026055953406331551838673302439325135327692516148052910667008572333562899613027622881) (1448320511135140945627216197633125000420632062379630397948987882684955581072497865353006981981702362457134219604841077850246660035704877415148511201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (734513958217 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734513958216 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G031082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834025585993 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834025585992 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364997669559 : Int) * 1 < (0 : Int) * 1834025585993 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364997669558 rfl
  have hBridge16 : q11EdgeS000G031082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G031082E2LogY) = N3.frac (364997669559) (1834025585993) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364997669559) (1834025585993))
  have hInt18 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (165773318163384391161232365924883679402211683532034052408179992567524647292531952673654781125707006836028805685947957950270865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (304032506986605088515588719659422595536003226830069820955142783695272775872156555394976253047060949408873787213198633905447246334699993945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364997669559 : Int) * (168015427705289188118190141571775206231014234668810526361482023002195459744394139369908233766574926640619517887304062706454988 : Int) * (304032506986605088515588719659422595536003226830069820955142783695272775872156555394976253047060949408873787213198633905447246334699993945 : Int) = (-61325239562389196721298554330546235604936811443071786304469074017274175547314458684393957976485641013187508736876098081088872926331310292 : Int) * 1834025585993 * 165773318163384391161232365924883679402211683532034052408179992567524647292531952673654781125707006836028805685947957950270865 := rfl
  have hBridge22 : (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogH0) = N3.frac (-61325239562389196721298554330546235604936811443071786304469074017274175547314458684393957976485641013187508736876098081088872926331310292) (304032506986605088515588719659422595536003226830069820955142783695272775872156555394976253047060949408873787213198633905447246334699993945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (304032506986605088515588719659422595536003226830069820955142783695272775872156555394976253047060949408873787213198633905447246334699993945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (304032506986605088515588719659422595536003226830069820955142783695272775872156555394976253047060949408873787213198633905447246334699993945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-61325239562389196721298554330546235604936811443071786304469074017274175547314458684393957976485641013187508736876098081088872926331310292 : Int) * (304032506986605088515588719659422595536003226830069820955142783695272775872156555394976253047060949408873787213198633905447246334699993945 : Int) = (-122650479124778393442597108661092471209873622886143572608938148034548351094628917368787915952971282026375017473752196162177745852662620584 : Int) * 1 * 304032506986605088515588719659422595536003226830069820955142783695272775872156555394976253047060949408873787213198633905447246334699993945 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogH0)) = N3.frac (-122650479124778393442597108661092471209873622886143572608938148034548351094628917368787915952971282026375017473752196162177745852662620584) (304032506986605088515588719659422595536003226830069820955142783695272775872156555394976253047060949408873787213198633905447246334699993945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1448320511135140945627216197633125000420632062379630397948987882684955581072497865353006981981702362457134219604841077850246660035704877415148511201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2656256874140308154418603337793393378524268089693245770625148286862531997781663716920290241933612067709158070454221406703936363371574692104125979390535549207593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364997669559 : Int) * (5590891947371359599645588304409538785674441030797980458026055953406331551838673302439325135327692516148052910667008572333562899613027622881 : Int) * (2656256874140308154418603337793393378524268089693245770625148286862531997781663716920290241933612067709158070454221406703936363371574692104125979390535549207593 : Int) = (2040662531546725529812002973445027940301193750311232613303133840293448904216407756920704064391300070190964287808884941167626140758097745267858505579479 : Int) * 1834025585993 * 1448320511135140945627216197633125000420632062379630397948987882684955581072497865353006981981702362457134219604841077850246660035704877415148511201 := rfl
  have hBridge32 : ((-q11EdgeS000G031082E2LogY) * q11EdgeS000G031082E2LogP6) = N3.frac (2040662531546725529812002973445027940301193750311232613303133840293448904216407756920704064391300070190964287808884941167626140758097745267858505579479) (2656256874140308154418603337793393378524268089693245770625148286862531997781663716920290241933612067709158070454221406703936363371574692104125979390535549207593) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834025585993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364997669559 : Int) * (-364997669559 : Int) * (3363649850076967037796049 : Int) = (133223298783500955254481 : Int) * 1834025585993 * 1834025585993 := rfl
  have hBridge37 : (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) = N3.frac (133223298783500955254481) (3363649850076967037796049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G031082E2LogY ^ 2) = (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogY) := pow_two q11EdgeS000G031082E2LogY
  have hBridge39 : (q11EdgeS000G031082E2LogY ^ 2) = N3.frac (133223298783500955254481) (3363649850076967037796049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3363649850076967037796049 - (133223298783500955254481 : Int) * 1) * (3363649850076967037796049 : Int) = (3230426551293466082541568 : Int) * 1 * 3363649850076967037796049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G031082E2LogY ^ 2)) = N3.frac (3230426551293466082541568) (3363649850076967037796049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2656256874140308154418603337793393378524268089693245770625148286862531997781663716920290241933612067709158070454221406703936363371574692104125979390535549207593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3363649850076967037796049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2551051124742455345670425651780647251968562014535763241386310374377437848419601736917872685048394982708056298882738377196129010553022890041313651601178389118976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3230426551293466082541568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2040662531546725529812002973445027940301193750311232613303133840293448904216407756920704064391300070190964287808884941167626140758097745267858505579479 : Int) * 3363649850076967037796049 * (2551051124742455345670425651780647251968562014535763241386310374377437848419601736917872685048394982708056298882738377196129010553022890041313651601178389118976 : Int) = (2040662531546725529812002973445027940301193750311232613303133840293448904216407756920704064391300070190964287808884941167626140758097745267858505579479 : Int) * 2656256874140308154418603337793393378524268089693245770625148286862531997781663716920290241933612067709158070454221406703936363371574692104125979390535549207593 * (3230426551293466082541568 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G031082E2LogY) * q11EdgeS000G031082E2LogP6) / ((1 : Rat) - (q11EdgeS000G031082E2LogY ^ 2))) = N3.frac (2040662531546725529812002973445027940301193750311232613303133840293448904216407756920704064391300070190964287808884941167626140758097745267858505579479) (2551051124742455345670425651780647251968562014535763241386310374377437848419601736917872685048394982708056298882738377196129010553022890041313651601178389118976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2551051124742455345670425651780647251968562014535763241386310374377437848419601736917872685048394982708056298882738377196129010553022890041313651601178389118976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1275525562371227672835212825890323625984281007267881620693155187188718924209800868458936342524197491354028149441369188598064505276511445020656825800589194559488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2040662531546725529812002973445027940301193750311232613303133840293448904216407756920704064391300070190964287808884941167626140758097745267858505579479 : Int) * (1275525562371227672835212825890323625984281007267881620693155187188718924209800868458936342524197491354028149441369188598064505276511445020656825800589194559488 : Int) = (2040662531546725529812002973445027940301193750311232613303133840293448904216407756920704064391300070190964287808884941167626140758097745267858505579479 : Int) * 1 * 2551051124742455345670425651780647251968562014535763241386310374377437848419601736917872685048394982708056298882738377196129010553022890041313651601178389118976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G031082E2LogY) * q11EdgeS000G031082E2LogP6) / ((1 : Rat) - (q11EdgeS000G031082E2LogY ^ 2)))) = N3.frac (2040662531546725529812002973445027940301193750311232613303133840293448904216407756920704064391300070190964287808884941167626140758097745267858505579479) (1275525562371227672835212825890323625984281007267881620693155187188718924209800868458936342524197491354028149441369188598064505276511445020656825800589194559488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS000G031082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS000G031082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS000G031082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS000G031082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((367256979109 : Int) * 1099511627776 - (734513958217 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G031082E2LogUp - q11EdgeS000G031082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734513958217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (734513958217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (734513958217 : Int) = (1 : Int) * 1099511627776 * (734513958217 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G031082E2LogUp - q11EdgeS000G031082E2LogDown) / q11EdgeS000G031082E2LogDown) = N3.frac (1) (734513958217) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (304032506986605088515588719659422595536003226830069820955142783695272775872156555394976253047060949408873787213198633905447246334699993945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1275525562371227672835212825890323625984281007267881620693155187188718924209800868458936342524197491354028149441369188598064505276511445020656825800589194559488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (491077341512922654041556937967774596003948187798134423966864747067656785820773334356690491871816034171300837534927137610254834531456906332952877933226839905402880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-122650479124778393442597108661092471209873622886143572608938148034548351094628917368787915952971282026375017473752196162177745852662620584 : Int) * 1275525562371227672835212825890323625984281007267881620693155187188718924209800868458936342524197491354028149441369188598064505276511445020656825800589194559488 - (2040662531546725529812002973445027940301193750311232613303133840293448904216407756920704064391300070190964287808884941167626140758097745267858505579479 : Int) * 304032506986605088515588719659422595536003226830069820955142783695272775872156555394976253047060949408873787213198633905447246334699993945) * (491077341512922654041556937967774596003948187798134423966864747067656785820773334356690491871816034171300837534927137610254834531456906332952877933226839905402880 : Int) = (-198106682932429634544831865545184459789234931533454286982645085056608557255013572298613478120556479342527752619478294997432078596339180498829457818412435644317271 : Int) * 304032506986605088515588719659422595536003226830069820955142783695272775872156555394976253047060949408873787213198633905447246334699993945 * 1275525562371227672835212825890323625984281007267881620693155187188718924209800868458936342524197491354028149441369188598064505276511445020656825800589194559488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082E2LogY) * q11EdgeS000G031082E2LogP6) / ((1 : Rat) - (q11EdgeS000G031082E2LogY ^ 2))))) = N3.frac (-198106682932429634544831865545184459789234931533454286982645085056608557255013572298613478120556479342527752619478294997432078596339180498829457818412435644317271) (491077341512922654041556937967774596003948187798134423966864747067656785820773334356690491871816034171300837534927137610254834531456906332952877933226839905402880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G031082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (491077341512922654041556937967774596003948187798134423966864747067656785820773334356690491871816034171300837534927137610254834531456906332952877933226839905402880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (46832784796993508724361127659585437393565005092442934414564585406079939443662007747334527194196322838907321694843972931886180356164637215895927232096370688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-198106682932429634544831865545184459789234931533454286982645085056608557255013572298613478120556479342527752619478294997432078596339180498829457818412435644317271 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 491077341512922654041556937967774596003948187798134423966864747067656785820773334356690491871816034171300837534927137610254834531456906332952877933226839905402880) * (46832784796993508724361127659585437393565005092442934414564585406079939443662007747334527194196322838907321694843972931886180356164637215895927232096370688000000000000000000000 : Int) = (-83816951021722897037708102969587610216374130111203220957020951757611679974211730078598813520897116219617334752337408662375152852301554599222600134362215646139983320215523813543 : Int) * 491077341512922654041556937967774596003948187798134423966864747067656785820773334356690491871816034171300837534927137610254834531456906332952877933226839905402880 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082E2LogY) * q11EdgeS000G031082E2LogP6) / ((1 : Rat) - (q11EdgeS000G031082E2LogY ^ 2))))) + ((q11EdgeS000G031082E2LogK : Rat) * L2.hi)) = N3.frac (-83816951021722897037708102969587610216374130111203220957020951757611679974211730078598813520897116219617334752337408662375152852301554599222600134362215646139983320215523813543) (46832784796993508724361127659585437393565005092442934414564585406079939443662007747334527194196322838907321694843972931886180356164637215895927232096370688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (304032506986605088515588719659422595536003226830069820955142783695272775872156555394976253047060949408873787213198633905447246334699993945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1275525562371227672835212825890323625984281007267881620693155187188718924209800868458936342524197491354028149441369188598064505276511445020656825800589194559488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (491077341512922654041556937967774596003948187798134423966864747067656785820773334356690491871816034171300837534927137610254834531456906332952877933226839905402880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-122650479124778393442597108661092471209873622886143572608938148034548351094628917368787915952971282026375017473752196162177745852662620584 : Int) * 1275525562371227672835212825890323625984281007267881620693155187188718924209800868458936342524197491354028149441369188598064505276511445020656825800589194559488 + (2040662531546725529812002973445027940301193750311232613303133840293448904216407756920704064391300070190964287808884941167626140758097745267858505579479 : Int) * 304032506986605088515588719659422595536003226830069820955142783695272775872156555394976253047060949408873787213198633905447246334699993945) * (491077341512922654041556937967774596003948187798134423966864747067656785820773334356690491871816034171300837534927137610254834531456906332952877933226839905402880 : Int) = (-198106681361119485253853207589942170236563417501535099242995972813195500229057916051979505291614349761226698572435793384590673897267052115094193962161386348118441 : Int) * 304032506986605088515588719659422595536003226830069820955142783695272775872156555394976253047060949408873787213198633905447246334699993945 * 1275525562371227672835212825890323625984281007267881620693155187188718924209800868458936342524197491354028149441369188598064505276511445020656825800589194559488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082E2LogY) * q11EdgeS000G031082E2LogP6) / ((1 : Rat) - (q11EdgeS000G031082E2LogY ^ 2))))) = N3.frac (-198106681361119485253853207589942170236563417501535099242995972813195500229057916051979505291614349761226698572435793384590673897267052115094193962161386348118441) (491077341512922654041556937967774596003948187798134423966864747067656785820773334356690491871816034171300837534927137610254834531456906332952877933226839905402880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (491077341512922654041556937967774596003948187798134423966864747067656785820773334356690491871816034171300837534927137610254834531456906332952877933226839905402880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734513958217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (491077341512922654041556937967774596003948187798134423966864747067656785820773334356690491871816034171300837534927137610254834531456906332952877933226839905402880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-198106681361119485253853207589942170236563417501535099242995972813195500229057916051979505291614349761226698572435793384590673897267052115094193962161386348118441 : Int) * 734513958217 + (1 : Int) * 491077341512922654041556937967774596003948187798134423966864747067656785820773334356690491871816034171300837534927137610254834531456906332952877933226839905402880) * (491077341512922654041556937967774596003948187798134423966864747067656785820773334356690491871816034171300837534927137610254834531456906332952877933226839905402880 : Int) = (-198106681360450910700545887082938451203156066560826967684705735562431256394699337567668439547018670852025420043601323779075230127833056503312668282051217760485801 : Int) * 491077341512922654041556937967774596003948187798134423966864747067656785820773334356690491871816034171300837534927137610254834531456906332952877933226839905402880 * 734513958217 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082E2LogY) * q11EdgeS000G031082E2LogP6) / ((1 : Rat) - (q11EdgeS000G031082E2LogY ^ 2))))) + ((q11EdgeS000G031082E2LogUp - q11EdgeS000G031082E2LogDown) / q11EdgeS000G031082E2LogDown)) = N3.frac (-198106681360450910700545887082938451203156066560826967684705735562431256394699337567668439547018670852025420043601323779075230127833056503312668282051217760485801) (491077341512922654041556937967774596003948187798134423966864747067656785820773334356690491871816034171300837534927137610254834531456906332952877933226839905402880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G031082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (491077341512922654041556937967774596003948187798134423966864747067656785820773334356690491871816034171300837534927137610254834531456906332952877933226839905402880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (46832784796993508724361127659585437393565005092442934414564585406079939443662007747334527194196322838907321694843972931886180356164637215895927232096370688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-198106681360450910700545887082938451203156066560826967684705735562431256394699337567668439547018670852025420043601323779075230127833056503312668282051217760485801 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 491077341512922654041556937967774596003948187798134423966864747067656785820773334356690491871816034171300837534927137610254834531456906332952877933226839905402880) * (46832784796993508724361127659585437393565005092442934414564585406079939443662007747334527194196322838907321694843972931886180356164637215895927232096370688000000000000000000000 : Int) = (-83816950871807323550877569641982185917690774889591924447283245967113559694113009125126642486543921490840811776451959893120520842454297150002200353571492637364522528068225603417 : Int) * 491077341512922654041556937967774596003948187798134423966864747067656785820773334356690491871816034171300837534927137610254834531456906332952877933226839905402880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082E2LogY) * q11EdgeS000G031082E2LogP6) / ((1 : Rat) - (q11EdgeS000G031082E2LogY ^ 2))))) + ((q11EdgeS000G031082E2LogUp - q11EdgeS000G031082E2LogDown) / q11EdgeS000G031082E2LogDown)) + ((q11EdgeS000G031082E2LogK : Rat) * L2.lo)) = N3.frac (-83816950871807323550877569641982185917690774889591924447283245967113559694113009125126642486543921490840811776451959893120520842454297150002200353571492637364522528068225603417) (46832784796993508724361127659585437393565005092442934414564585406079939443662007747334527194196322838907321694843972931886180356164637215895927232096370688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (46832784796993508724361127659585437393565005092442934414564585406079939443662007747334527194196322838907321694843972931886180356164637215895927232096370688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1967803380743 : Int) * 46832784796993508724361127659585437393565005092442934414564585406079939443662007747334527194196322838907321694843972931886180356164637215895927232096370688000000000000000000000 ≤ (-83816951021722897037708102969587610216374130111203220957020951757611679974211730078598813520897116219617334752337408662375152852301554599222600134362215646139983320215523813543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17390552082607582907738220460259886860148213395309457655877897595292388238618484087128124805183769800240508117380249530917349137540409064200622349620189616340364626844956229632 rfl
  have hInt115 : (-83816951021722897037708102969587610216374130111203220957020951757611679974211730078598813520897116219617334752337408662375152852301554599222600134362215646139983320215523813543 : Int) * 1099511627776 < ((-1967803380743 : Int)+1) * 46832784796993508724361127659585437393565005092442934414564585406079939443662007747334527194196322838907321694843972931886180356164637215895927232096370688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29442232714385925816622907199325550533416791697133476758686687810787551205043523660206402389012553038666813577463723400968831218624228151695304882476181071659635373155043770367 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082E2LogY) * q11EdgeS000G031082E2LogP6) / ((1 : Rat) - (q11EdgeS000G031082E2LogY ^ 2))))) + ((q11EdgeS000G031082E2LogK : Rat) * L2.hi))) = N3.frac (-1967803380743) 1099511627776 := root129_rdn_cert (-1967803380743 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (46832784796993508724361127659585437393565005092442934414564585406079939443662007747334527194196322838907321694843972931886180356164637215895927232096370688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1967803377223 : Int)-1) * 46832784796993508724361127659585437393565005092442934414564585406079939443662007747334527194196322838907321694843972931886180356164637215895927232096370688000000000000000000000 < (-83816950871807323550877569641982185917690774889591924447283245967113559694113009125126642486543921490840811776451959893120520842454297150002200353571492637364522528068225603417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46737084940038179974587933271584812215961132060115581317470916639567219519798754315285679971301305834648835156855765598481174915845471489114124381134966602682618002974502289407 rfl
  have hInt119 : (-83816950871807323550877569641982185917690774889591924447283245967113559694113009125126642486543921490840811776451959893120520842454297150002200353571492637364522528068225603417 : Int) * 1099511627776 ≤ (-1967803377223 : Int) * 46832784796993508724361127659585437393565005092442934414564585406079939443662007747334527194196322838907321694843972931886180356164637215895927232096370688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95699856955328749773194388000625177603873032327353097093668766512719923863253432048847222895017004258486537988207333405005440319165726781802850961404085317381997025497710592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082E2LogY) * q11EdgeS000G031082E2LogP6) / ((1 : Rat) - (q11EdgeS000G031082E2LogY ^ 2))))) + ((q11EdgeS000G031082E2LogUp - q11EdgeS000G031082E2LogDown) / q11EdgeS000G031082E2LogDown)) + ((q11EdgeS000G031082E2LogK : Rat) * L2.lo))) = N3.frac (-1967803377223) 1099511627776 := root129_rup_cert (-1967803377223 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G031082E2LogPositive.lo = N3.frac (-1967803380743) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G031082E2LogPositive.hi = N3.frac (-1967803377223) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1967803380743 : Int) * 1099511627776 = (-1967803380743 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082E2LogY) * q11EdgeS000G031082E2LogP6) / ((1 : Rat) - (q11EdgeS000G031082E2LogY ^ 2))))) + ((q11EdgeS000G031082E2LogK : Rat) * L2.hi))) = q11EdgeS000G031082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1967803377223 : Int) * 1099511627776 = (-1967803377223 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G031082E2LogY * q11EdgeS000G031082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082E2LogY) * q11EdgeS000G031082E2LogP6) / ((1 : Rat) - (q11EdgeS000G031082E2LogY ^ 2))))) + ((q11EdgeS000G031082E2LogUp - q11EdgeS000G031082E2LogDown) / q11EdgeS000G031082E2LogDown)) + ((q11EdgeS000G031082E2LogK : Rat) * L2.lo))) = q11EdgeS000G031082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G031082E2LogValue : QI := ⟨((-1967803380743 : Rat) / 1099511627776), ((-1967803377223 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G031082E2LogValue_exact : logI q11EdgeS000G031082E2LogArgument = q11EdgeS000G031082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G031082E2LogArgument q11EdgeS000G031082E2LogK q11EdgeS000G031082E2LogPositive q11EdgeS000G031082E2LogValue q11EdgeS000G031082E2LogK_exact q11EdgeS000G031082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082E2LogArgument = N3.frac (4180106067693652489878139416814500508584401) (25029205641900528618149519113985010025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25029205641900528618149519113985010025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25029205641900528618149519113985010024999999 rfl
  have hInt7 : (0 : Int) * 25029205641900528618149519113985010025000000 < (4180106067693652489878139416814500508584401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4180106067693652489878139416814500508584400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G031082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082E2LogPositive.lo = N3.frac (-1967803380743) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G031082E2LogPositive.hi = N3.frac (-1967803377223) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G031082E2LogValue.lo = N3.frac (-1967803380743) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G031082E2LogValue.hi = N3.frac (-1967803377223) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1967803380743 : Int) * 1099511627776 = (-1967803380743 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G031082E2LogPositive.lo = q11EdgeS000G031082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1967803377223 : Int) * 1099511627776 = (-1967803377223 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G031082E2LogPositive.hi = q11EdgeS000G031082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G031082E2AtanMagnitude : Rat := ((2025722035863094159049 : Rat) / 276688093550000000000)
def q11EdgeS000G031082E2AtanReduced : Rat := ((276688093550000000000 : Rat) / 2025722035863094159049)
def q11EdgeS000G031082E2AtanRatio : Rat := ((-918969661663094159049 : Rat) / 8379576237002376636196)
def q11EdgeS000G031082E2AtanDown : Rat := ((-15072627183 : Rat) / 137438953472)
def q11EdgeS000G031082E2AtanUp : Rat := ((-120581017463 : Rat) / 1099511627776)
def q11EdgeS000G031082E2AtanIndex : Nat := 1
theorem q11EdgeS000G031082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G031082E2AtanArgument = q11EdgeS000G031082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G031082E2AtanArgument = N3.frac (2025722035863094159049) (276688093550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (0 : Int) * 276688093550000000000 ≤ (2025722035863094159049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2025722035863094159049 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G031082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G031082E2AtanMagnitude = N3.frac (2025722035863094159049) (276688093550000000000) := rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2025722035863094159049 : Int) * 276688093550000000000 = (2025722035863094159049 : Int) * 276688093550000000000 := rfl
  have hBridge11 : q11EdgeS000G031082E2AtanArgument = q11EdgeS000G031082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G031082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G031082E2AtanMagnitude = q11EdgeS000G031082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G031082E2AtanMagnitude = N3.frac (2025722035863094159049) (276688093550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (1 : Int) * 276688093550000000000 < (2025722035863094159049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1749033942313094159048 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G031082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2025722035863094159049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2025722035863094159049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 276688093550000000000 * (2025722035863094159049 : Int) = (276688093550000000000 : Int) * 1 * (2025722035863094159049 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G031082E2AtanMagnitude) = N3.frac (276688093550000000000) (2025722035863094159049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G031082E2AtanReduced = N3.frac (276688093550000000000) (2025722035863094159049) := rfl
  have hInt14 : (2025722035863094159049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2025722035863094159049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (276688093550000000000 : Int) * 2025722035863094159049 = (276688093550000000000 : Int) * 2025722035863094159049 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G031082E2AtanMagnitude) = q11EdgeS000G031082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G031082E2AtanIndex_exact : atIdx q11EdgeS000G031082E2AtanReduced = q11EdgeS000G031082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G031082E2AtanReduced = N3.frac (276688093550000000000) (2025722035863094159049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2025722035863094159049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2025722035863094159048 rfl
  have hInt12 : (1 : Int) * 2025722035863094159049 ≤ (276688093550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187782712536905840951 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS000G031082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2025722035863094159049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2025722035863094159048 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (276688093550000000000 : Int) * 8 < (3 : Int) * 2025722035863094159049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3863661359189282477146 rfl
  have hBridge25 : q11EdgeS000G031082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS000G031082E2AtanIndex]
theorem q11EdgeS000G031082E2AtanRatio_exact : (q11EdgeS000G031082E2AtanReduced - (q11EdgeS000G031082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G031082E2AtanReduced * ((q11EdgeS000G031082E2AtanIndex : Rat) / 4)) = q11EdgeS000G031082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G031082E2AtanReduced = N3.frac (276688093550000000000) (2025722035863094159049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS000G031082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS000G031082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS000G031082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G031082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2025722035863094159049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8102888143452376636196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((276688093550000000000 : Int) * 4 - (1 : Int) * 2025722035863094159049) * (8102888143452376636196 : Int) = (-918969661663094159049 : Int) * 2025722035863094159049 * 4 := rfl
  have hBridge16 : (q11EdgeS000G031082E2AtanReduced - ((q11EdgeS000G031082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-918969661663094159049) (8102888143452376636196) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2025722035863094159049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2025722035863094159049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (276688093550000000000 : Int) * (1 : Int) * (2025722035863094159049 : Int) = (69172023387500000000 : Int) * 2025722035863094159049 * 4 := rfl
  have hBridge22 : (q11EdgeS000G031082E2AtanReduced * ((q11EdgeS000G031082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (69172023387500000000) (2025722035863094159049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2025722035863094159049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2025722035863094159049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2025722035863094159049 + (69172023387500000000 : Int) * 1) * (2025722035863094159049 : Int) = (2094894059250594159049 : Int) * 1 * 2025722035863094159049 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G031082E2AtanReduced * ((q11EdgeS000G031082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2094894059250594159049) (2025722035863094159049) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8102888143452376636196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2025722035863094159049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8379576237002376636196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2094894059250594159049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-918969661663094159049 : Int) * 2025722035863094159049 * (8379576237002376636196 : Int) = (-918969661663094159049 : Int) * 8102888143452376636196 * (2094894059250594159049 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082E2AtanReduced - ((q11EdgeS000G031082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082E2AtanReduced * ((q11EdgeS000G031082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-918969661663094159049) (8379576237002376636196) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G031082E2AtanRatio = N3.frac (-918969661663094159049) (8379576237002376636196) := rfl
  have hInt35 : (8379576237002376636196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8379576237002376636196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-918969661663094159049 : Int) * 8379576237002376636196 = (-918969661663094159049 : Int) * 8379576237002376636196 := rfl
  have hBridge38 : ((q11EdgeS000G031082E2AtanReduced - ((q11EdgeS000G031082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082E2AtanReduced * ((q11EdgeS000G031082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G031082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G031082E2AtanDown_exact : rdn q11EdgeS000G031082E2AtanRatio = q11EdgeS000G031082E2AtanDown := by
  have hBridge1 : q11EdgeS000G031082E2AtanRatio = N3.frac (-918969661663094159049) (8379576237002376636196) := rfl
  have hInt2 : 0 < (8379576237002376636196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-120581017464 : Int) * 8379576237002376636196 ≤ (-918969661663094159049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2954338057931620381920 rfl
  have hInt4 : (-918969661663094159049 : Int) * 1099511627776 < ((-120581017464 : Int)+1) * 8379576237002376636196 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5425238179070756254275 rfl
  have hBridge5 : (rdn q11EdgeS000G031082E2AtanRatio) = N3.frac (-120581017464) 1099511627776 := root129_rdn_cert (-120581017464 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082E2AtanDown = N3.frac (-15072627183) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-120581017464 : Int) * 137438953472 = (-15072627183 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G031082E2AtanRatio) = q11EdgeS000G031082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G031082E2AtanUp_exact : rup q11EdgeS000G031082E2AtanRatio = q11EdgeS000G031082E2AtanUp := by
  have hBridge1 : q11EdgeS000G031082E2AtanRatio = N3.frac (-918969661663094159049) (8379576237002376636196) := rfl
  have hInt2 : 0 < (8379576237002376636196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-120581017463 : Int)-1) * 8379576237002376636196 < (-918969661663094159049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2954338057931620381919 rfl
  have hInt4 : (-918969661663094159049 : Int) * 1099511627776 ≤ (-120581017463 : Int) * 8379576237002376636196 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5425238179070756254276 rfl
  have hBridge5 : (rup q11EdgeS000G031082E2AtanRatio) = N3.frac (-120581017463) 1099511627776 := root129_rup_cert (-120581017463 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082E2AtanUp = N3.frac (-120581017463) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-120581017463 : Int) * 1099511627776 = (-120581017463 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G031082E2AtanRatio) = q11EdgeS000G031082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G031082E2AtanH0 : Rat := ((922204087098760667360889322193738383239361123293515383018379790188064752388134468106348796287009908577366807129853 : Rat) / (385 * 2 ^ 370))
def q11EdgeS000G031082E2AtanH1 : Rat := ((48665477377242202955346482185271103527677441156328047258299315011684534399968539081556975849 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS000G031082E2AtanH2 : Rat := ((514561858918268476099221759019204268751508131844669626077629418150333 : Rat) / (385 * 2 ^ 222))
def q11EdgeS000G031082E2AtanH3 : Rat := ((3888577250754907074954523395538712070185505735 : Rat) / (77 * 2 ^ 148))
def q11EdgeS000G031082E2AtanH4 : Rat := ((205739468434484994763223 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G031082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082E2AtanP1 : Rat := ((227184090197710515489 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G031082E2AtanP2 : Rat := ((51612610838961467128688187954926108909121 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G031082E2AtanP3 : Rat := ((11725564036177953349400159305709519410673308774217268363875169 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G031082E2AtanP4 : Rat := ((2663861597614082719737949839769548596921701364738236941856531983568421288636992641 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G031082E2AtanP5 : Rat := ((605186973466575003524022559818967885519295931862040703233370762566364602348750764160623163246809516449 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G031082E2AtanP6 : Rat := ((137488851966509816083656167649959275707598902886736059851818081394015409326869775095729800912527337398806604841722614778561 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G031082E2AtanH6_exact : hsum (-q11EdgeS000G031082E2AtanDown ^ 2) 6 0 = q11EdgeS000G031082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G031082E2AtanDown = N3.frac (-15072627183) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15072627183 : Int) * (-15072627183 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227184090197710515489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E2AtanDown ^ 2) = (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) := pow_two q11EdgeS000G031082E2AtanDown
  have hBridge8 : (q11EdgeS000G031082E2AtanDown ^ 2) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082E2AtanDown ^ 2)) = N3.frac (-227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G031082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G031082E2AtanH5_exact : hsum (-q11EdgeS000G031082E2AtanDown ^ 2) 5 1 = q11EdgeS000G031082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G031082E2AtanDown = N3.frac (-15072627183) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15072627183 : Int) * (-15072627183 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227184090197710515489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E2AtanDown ^ 2) = (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) := pow_two q11EdgeS000G031082E2AtanDown
  have hBridge8 : (q11EdgeS000G031082E2AtanDown ^ 2) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082E2AtanDown ^ 2)) = N3.frac (-227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-227184090197710515489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082E2AtanDown ^ 2)) * q11EdgeS000G031082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082E2AtanDown ^ 2)) * q11EdgeS000G031082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082E2AtanDown ^ 2)) * q11EdgeS000G031082E2AtanH6)) = q11EdgeS000G031082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082E2AtanDown ^ 2) 5 0 q11EdgeS000G031082E2AtanH6 q11EdgeS000G031082E2AtanH5 q11EdgeS000G031082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_898e969f7bda72c7 : q11EdgeS000G031082E2AtanH4 = N3.frac (205739468434484994763223) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G031082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E2AtanH4_exact : hsum (-q11EdgeS000G031082E2AtanDown ^ 2) 4 2 = q11EdgeS000G031082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G031082E2AtanDown = N3.frac (-15072627183) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15072627183 : Int) * (-15072627183 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227184090197710515489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E2AtanDown ^ 2) = (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) := pow_two q11EdgeS000G031082E2AtanDown
  have hBridge8 : (q11EdgeS000G031082E2AtanDown ^ 2) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082E2AtanDown ^ 2)) = N3.frac (-227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082E2AtanH4 = N3.frac (205739468434484994763223) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_898e969f7bda72c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-227184090197710515489 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-227184090197710515489 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082E2AtanDown ^ 2)) * q11EdgeS000G031082E2AtanH5) = N3.frac (-227184090197710515489) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-227184090197710515489 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (205739468434484994763223 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082E2AtanDown ^ 2)) * q11EdgeS000G031082E2AtanH5)) = N3.frac (205739468434484994763223) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (205739468434484994763223 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (205739468434484994763223 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082E2AtanDown ^ 2)) * q11EdgeS000G031082E2AtanH5)) = q11EdgeS000G031082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082E2AtanDown ^ 2) 4 1 q11EdgeS000G031082E2AtanH5 q11EdgeS000G031082E2AtanH4 q11EdgeS000G031082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ebaadaea3121f1cb : q11EdgeS000G031082E2AtanH3 = N3.frac (3888577250754907074954523395538712070185505735) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G031082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E2AtanH3_exact : hsum (-q11EdgeS000G031082E2AtanDown ^ 2) 3 3 = q11EdgeS000G031082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G031082E2AtanDown = N3.frac (-15072627183) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15072627183 : Int) * (-15072627183 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227184090197710515489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E2AtanDown ^ 2) = (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) := pow_two q11EdgeS000G031082E2AtanDown
  have hBridge8 : (q11EdgeS000G031082E2AtanDown ^ 2) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082E2AtanDown ^ 2)) = N3.frac (-227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082E2AtanH3 = N3.frac (3888577250754907074954523395538712070185505735) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ebaadaea3121f1cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082E2AtanH4 = N3.frac (205739468434484994763223) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_898e969f7bda72c7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-227184090197710515489 : Int) * (205739468434484994763223 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-5193414883783228279394717206771364981006783 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082E2AtanDown ^ 2)) * q11EdgeS000G031082E2AtanH4) = N3.frac (-5193414883783228279394717206771364981006783) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-5193414883783228279394717206771364981006783 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3888577250754907074954523395538712070185505735 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082E2AtanDown ^ 2)) * q11EdgeS000G031082E2AtanH4)) = N3.frac (3888577250754907074954523395538712070185505735) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3888577250754907074954523395538712070185505735 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3888577250754907074954523395538712070185505735 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082E2AtanDown ^ 2)) * q11EdgeS000G031082E2AtanH4)) = q11EdgeS000G031082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082E2AtanDown ^ 2) 3 2 q11EdgeS000G031082E2AtanH4 q11EdgeS000G031082E2AtanH3 q11EdgeS000G031082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_65f6048d860416c7 : q11EdgeS000G031082E2AtanH2 = N3.frac (514561858918268476099221759019204268751508131844669626077629418150333) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G031082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E2AtanH2_exact : hsum (-q11EdgeS000G031082E2AtanDown ^ 2) 2 4 = q11EdgeS000G031082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G031082E2AtanDown = N3.frac (-15072627183) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15072627183 : Int) * (-15072627183 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227184090197710515489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E2AtanDown ^ 2) = (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) := pow_two q11EdgeS000G031082E2AtanDown
  have hBridge8 : (q11EdgeS000G031082E2AtanDown ^ 2) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082E2AtanDown ^ 2)) = N3.frac (-227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082E2AtanH2 = N3.frac (514561858918268476099221759019204268751508131844669626077629418150333) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_65f6048d860416c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082E2AtanH3 = N3.frac (3888577250754907074954523395538712070185505735) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ebaadaea3121f1cb
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-227184090197710515489 : Int) * (3888577250754907074954523395538712070185505735 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-883422884876267989623656281184724343201379657847278836723015829415 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082E2AtanDown ^ 2)) * q11EdgeS000G031082E2AtanH3) = N3.frac (-883422884876267989623656281184724343201379657847278836723015829415) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-883422884876267989623656281184724343201379657847278836723015829415 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (514561858918268476099221759019204268751508131844669626077629418150333 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082E2AtanDown ^ 2)) * q11EdgeS000G031082E2AtanH3)) = N3.frac (514561858918268476099221759019204268751508131844669626077629418150333) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (514561858918268476099221759019204268751508131844669626077629418150333 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (514561858918268476099221759019204268751508131844669626077629418150333 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082E2AtanDown ^ 2)) * q11EdgeS000G031082E2AtanH3)) = q11EdgeS000G031082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082E2AtanDown ^ 2) 2 3 q11EdgeS000G031082E2AtanH3 q11EdgeS000G031082E2AtanH2 q11EdgeS000G031082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_392e3dac833a149f : q11EdgeS000G031082E2AtanH1 = N3.frac (48665477377242202955346482185271103527677441156328047258299315011684534399968539081556975849) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G031082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E2AtanH1_exact : hsum (-q11EdgeS000G031082E2AtanDown ^ 2) 1 5 = q11EdgeS000G031082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G031082E2AtanDown = N3.frac (-15072627183) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15072627183 : Int) * (-15072627183 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227184090197710515489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E2AtanDown ^ 2) = (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) := pow_two q11EdgeS000G031082E2AtanDown
  have hBridge8 : (q11EdgeS000G031082E2AtanDown ^ 2) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082E2AtanDown ^ 2)) = N3.frac (-227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082E2AtanH1 = N3.frac (48665477377242202955346482185271103527677441156328047258299315011684534399968539081556975849) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_392e3dac833a149f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082E2AtanH2 = N3.frac (514561858918268476099221759019204268751508131844669626077629418150333) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_65f6048d860416c7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-227184090197710515489 : Int) * (514561858918268476099221759019204268751508131844669626077629418150333 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-116900267768789498495997397359852824207839022086181257544271516968421875195583470327007837 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082E2AtanDown ^ 2)) * q11EdgeS000G031082E2AtanH2) = N3.frac (-116900267768789498495997397359852824207839022086181257544271516968421875195583470327007837) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-116900267768789498495997397359852824207839022086181257544271516968421875195583470327007837 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48665477377242202955346482185271103527677441156328047258299315011684534399968539081556975849 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082E2AtanDown ^ 2)) * q11EdgeS000G031082E2AtanH2)) = N3.frac (48665477377242202955346482185271103527677441156328047258299315011684534399968539081556975849) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48665477377242202955346482185271103527677441156328047258299315011684534399968539081556975849 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48665477377242202955346482185271103527677441156328047258299315011684534399968539081556975849 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082E2AtanDown ^ 2)) * q11EdgeS000G031082E2AtanH2)) = q11EdgeS000G031082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082E2AtanDown ^ 2) 1 4 q11EdgeS000G031082E2AtanH2 q11EdgeS000G031082E2AtanH1 q11EdgeS000G031082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0c5b8ec5f03eeead : q11EdgeS000G031082E2AtanH0 = N3.frac (922204087098760667360889322193738383239361123293515383018379790188064752388134468106348796287009908577366807129853) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G031082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E2AtanH0_exact : hsum (-q11EdgeS000G031082E2AtanDown ^ 2) 0 6 = q11EdgeS000G031082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G031082E2AtanDown = N3.frac (-15072627183) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15072627183 : Int) * (-15072627183 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227184090197710515489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E2AtanDown ^ 2) = (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) := pow_two q11EdgeS000G031082E2AtanDown
  have hBridge8 : (q11EdgeS000G031082E2AtanDown ^ 2) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082E2AtanDown ^ 2)) = N3.frac (-227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082E2AtanH0 = N3.frac (922204087098760667360889322193738383239361123293515383018379790188064752388134468106348796287009908577366807129853) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0c5b8ec5f03eeead
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082E2AtanH1 = N3.frac (48665477377242202955346482185271103527677441156328047258299315011684534399968539081556975849) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_392e3dac833a149f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-227184090197710515489 : Int) * (48665477377242202955346482185271103527677441156328047258299315011684534399968539081556975849 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-3685340733995344402259508284489846433227964788100642809262602428793333673048764644779896836201304905943237808387 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082E2AtanDown ^ 2)) * q11EdgeS000G031082E2AtanH1) = N3.frac (-3685340733995344402259508284489846433227964788100642809262602428793333673048764644779896836201304905943237808387) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-3685340733995344402259508284489846433227964788100642809262602428793333673048764644779896836201304905943237808387 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (922204087098760667360889322193738383239361123293515383018379790188064752388134468106348796287009908577366807129853 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082E2AtanDown ^ 2)) * q11EdgeS000G031082E2AtanH1)) = N3.frac (922204087098760667360889322193738383239361123293515383018379790188064752388134468106348796287009908577366807129853) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (922204087098760667360889322193738383239361123293515383018379790188064752388134468106348796287009908577366807129853 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (922204087098760667360889322193738383239361123293515383018379790188064752388134468106348796287009908577366807129853 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082E2AtanDown ^ 2)) * q11EdgeS000G031082E2AtanH1)) = q11EdgeS000G031082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082E2AtanDown ^ 2) 0 5 q11EdgeS000G031082E2AtanH1 q11EdgeS000G031082E2AtanH0 q11EdgeS000G031082E2AtanH1_exact hBridge33
theorem q11EdgeS000G031082E2AtanP0_exact : (q11EdgeS000G031082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G031082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G031082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d13b356439a17eb7 : q11EdgeS000G031082E2AtanP1 = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G031082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E2AtanP1_exact : (q11EdgeS000G031082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G031082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G031082E2AtanP1 = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d13b356439a17eb7
  have hBridge2 : q11EdgeS000G031082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082E2AtanDown = N3.frac (-15072627183) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15072627183 : Int) * (-15072627183 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227184090197710515489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E2AtanDown ^ 2) = (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) := pow_two q11EdgeS000G031082E2AtanDown
  have hBridge10 : (q11EdgeS000G031082E2AtanDown ^ 2) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (227184090197710515489 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227184090197710515489 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082E2AtanP0 * (q11EdgeS000G031082E2AtanDown ^ 2)) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (227184090197710515489 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (227184090197710515489 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082E2AtanP0 * (q11EdgeS000G031082E2AtanDown ^ 2)) = q11EdgeS000G031082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E2AtanDown ^ 2) 0 q11EdgeS000G031082E2AtanP0 q11EdgeS000G031082E2AtanP1 q11EdgeS000G031082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_489cf5717ef759aa : q11EdgeS000G031082E2AtanP2 = N3.frac (51612610838961467128688187954926108909121) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G031082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E2AtanP2_exact : (q11EdgeS000G031082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G031082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G031082E2AtanP2 = N3.frac (51612610838961467128688187954926108909121) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_489cf5717ef759aa
  have hBridge2 : q11EdgeS000G031082E2AtanP1 = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d13b356439a17eb7
  have hBridge3 : q11EdgeS000G031082E2AtanDown = N3.frac (-15072627183) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15072627183 : Int) * (-15072627183 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227184090197710515489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E2AtanDown ^ 2) = (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) := pow_two q11EdgeS000G031082E2AtanDown
  have hBridge10 : (q11EdgeS000G031082E2AtanDown ^ 2) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (227184090197710515489 : Int) * (227184090197710515489 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (51612610838961467128688187954926108909121 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082E2AtanP1 * (q11EdgeS000G031082E2AtanDown ^ 2)) = N3.frac (51612610838961467128688187954926108909121) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51612610838961467128688187954926108909121 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (51612610838961467128688187954926108909121 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082E2AtanP1 * (q11EdgeS000G031082E2AtanDown ^ 2)) = q11EdgeS000G031082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E2AtanDown ^ 2) 1 q11EdgeS000G031082E2AtanP1 q11EdgeS000G031082E2AtanP2 q11EdgeS000G031082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_030ded4f822f3864 : q11EdgeS000G031082E2AtanP3 = N3.frac (11725564036177953349400159305709519410673308774217268363875169) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G031082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E2AtanP3_exact : (q11EdgeS000G031082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G031082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G031082E2AtanP3 = N3.frac (11725564036177953349400159305709519410673308774217268363875169) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_030ded4f822f3864
  have hBridge2 : q11EdgeS000G031082E2AtanP2 = N3.frac (51612610838961467128688187954926108909121) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_489cf5717ef759aa
  have hBridge3 : q11EdgeS000G031082E2AtanDown = N3.frac (-15072627183) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15072627183 : Int) * (-15072627183 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227184090197710515489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E2AtanDown ^ 2) = (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) := pow_two q11EdgeS000G031082E2AtanDown
  have hBridge10 : (q11EdgeS000G031082E2AtanDown ^ 2) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51612610838961467128688187954926108909121 : Int) * (227184090197710515489 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (11725564036177953349400159305709519410673308774217268363875169 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082E2AtanP2 * (q11EdgeS000G031082E2AtanDown ^ 2)) = N3.frac (11725564036177953349400159305709519410673308774217268363875169) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11725564036177953349400159305709519410673308774217268363875169 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (11725564036177953349400159305709519410673308774217268363875169 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082E2AtanP2 * (q11EdgeS000G031082E2AtanDown ^ 2)) = q11EdgeS000G031082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E2AtanDown ^ 2) 2 q11EdgeS000G031082E2AtanP2 q11EdgeS000G031082E2AtanP3 q11EdgeS000G031082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_118a4d82edfddd6a : q11EdgeS000G031082E2AtanP4 = N3.frac (2663861597614082719737949839769548596921701364738236941856531983568421288636992641) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G031082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E2AtanP4_exact : (q11EdgeS000G031082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G031082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G031082E2AtanP4 = N3.frac (2663861597614082719737949839769548596921701364738236941856531983568421288636992641) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_118a4d82edfddd6a
  have hBridge2 : q11EdgeS000G031082E2AtanP3 = N3.frac (11725564036177953349400159305709519410673308774217268363875169) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_030ded4f822f3864
  have hBridge3 : q11EdgeS000G031082E2AtanDown = N3.frac (-15072627183) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15072627183 : Int) * (-15072627183 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227184090197710515489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E2AtanDown ^ 2) = (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) := pow_two q11EdgeS000G031082E2AtanDown
  have hBridge10 : (q11EdgeS000G031082E2AtanDown ^ 2) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11725564036177953349400159305709519410673308774217268363875169 : Int) * (227184090197710515489 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (2663861597614082719737949839769548596921701364738236941856531983568421288636992641 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082E2AtanP3 * (q11EdgeS000G031082E2AtanDown ^ 2)) = N3.frac (2663861597614082719737949839769548596921701364738236941856531983568421288636992641) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2663861597614082719737949839769548596921701364738236941856531983568421288636992641 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (2663861597614082719737949839769548596921701364738236941856531983568421288636992641 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082E2AtanP3 * (q11EdgeS000G031082E2AtanDown ^ 2)) = q11EdgeS000G031082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E2AtanDown ^ 2) 3 q11EdgeS000G031082E2AtanP3 q11EdgeS000G031082E2AtanP4 q11EdgeS000G031082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_575c34f287ad1a9d : q11EdgeS000G031082E2AtanP5 = N3.frac (605186973466575003524022559818967885519295931862040703233370762566364602348750764160623163246809516449) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G031082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E2AtanP5_exact : (q11EdgeS000G031082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G031082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G031082E2AtanP5 = N3.frac (605186973466575003524022559818967885519295931862040703233370762566364602348750764160623163246809516449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_575c34f287ad1a9d
  have hBridge2 : q11EdgeS000G031082E2AtanP4 = N3.frac (2663861597614082719737949839769548596921701364738236941856531983568421288636992641) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_118a4d82edfddd6a
  have hBridge3 : q11EdgeS000G031082E2AtanDown = N3.frac (-15072627183) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15072627183 : Int) * (-15072627183 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227184090197710515489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E2AtanDown ^ 2) = (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) := pow_two q11EdgeS000G031082E2AtanDown
  have hBridge10 : (q11EdgeS000G031082E2AtanDown ^ 2) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2663861597614082719737949839769548596921701364738236941856531983568421288636992641 : Int) * (227184090197710515489 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (605186973466575003524022559818967885519295931862040703233370762566364602348750764160623163246809516449 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082E2AtanP4 * (q11EdgeS000G031082E2AtanDown ^ 2)) = N3.frac (605186973466575003524022559818967885519295931862040703233370762566364602348750764160623163246809516449) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (605186973466575003524022559818967885519295931862040703233370762566364602348750764160623163246809516449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (605186973466575003524022559818967885519295931862040703233370762566364602348750764160623163246809516449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082E2AtanP4 * (q11EdgeS000G031082E2AtanDown ^ 2)) = q11EdgeS000G031082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E2AtanDown ^ 2) 4 q11EdgeS000G031082E2AtanP4 q11EdgeS000G031082E2AtanP5 q11EdgeS000G031082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4df3af00f5a06015 : q11EdgeS000G031082E2AtanP6 = N3.frac (137488851966509816083656167649959275707598902886736059851818081394015409326869775095729800912527337398806604841722614778561) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G031082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E2AtanP6_exact : (q11EdgeS000G031082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G031082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G031082E2AtanP6 = N3.frac (137488851966509816083656167649959275707598902886736059851818081394015409326869775095729800912527337398806604841722614778561) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_4df3af00f5a06015
  have hBridge2 : q11EdgeS000G031082E2AtanP5 = N3.frac (605186973466575003524022559818967885519295931862040703233370762566364602348750764160623163246809516449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_575c34f287ad1a9d
  have hBridge3 : q11EdgeS000G031082E2AtanDown = N3.frac (-15072627183) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15072627183 : Int) * (-15072627183 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227184090197710515489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E2AtanDown ^ 2) = (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanDown) := pow_two q11EdgeS000G031082E2AtanDown
  have hBridge10 : (q11EdgeS000G031082E2AtanDown ^ 2) = N3.frac (227184090197710515489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (605186973466575003524022559818967885519295931862040703233370762566364602348750764160623163246809516449 : Int) * (227184090197710515489 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (137488851966509816083656167649959275707598902886736059851818081394015409326869775095729800912527337398806604841722614778561 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082E2AtanP5 * (q11EdgeS000G031082E2AtanDown ^ 2)) = N3.frac (137488851966509816083656167649959275707598902886736059851818081394015409326869775095729800912527337398806604841722614778561) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137488851966509816083656167649959275707598902886736059851818081394015409326869775095729800912527337398806604841722614778561 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (137488851966509816083656167649959275707598902886736059851818081394015409326869775095729800912527337398806604841722614778561 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082E2AtanP5 * (q11EdgeS000G031082E2AtanDown ^ 2)) = q11EdgeS000G031082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E2AtanDown ^ 2) 5 q11EdgeS000G031082E2AtanP5 q11EdgeS000G031082E2AtanP6 q11EdgeS000G031082E2AtanP5_exact hBridge19
def q11EdgeS000G031082E2AtanSeries : QI := ⟨((-3413335921347799806373481561143560919914184238351007369023481339224500299133711333438458575354213364593727679817482720283736113442045814714374265263 : Rat) / (5005 * 2 ^ 481)), ((-3413335921317783591548234013115470963860312722366632587232831200901505844829807553266388431557509172400470634080286660990690184567977565081128166993 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS000G031082E2AtanShifted : QI := ⟨((404541927458126689045089215921349703356984857857486601778732452110814643128183457567464804312602912482574852159026045148011277169035372749321080954366924797594497 : Rat) / (477313995361328125 * 2 ^ 481)), ((404541927460989258366506543230521010017268050732856052465352885263885777384937770321501715896300794172415700501971827671706809398947063482621572930446803745027199 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS000G031082E2AtanPositive : QI := ⟨((4276601630249341474871638995199271376896021002913245880339117257373644293165284118984273595734471268650389776574244134174917478113287995283029832200969830888721281 : Rat) / (477313995361328125 * 2 ^ 481)), ((4276601630252204044207956865239090286703872797525747210222163828168658577570477915936809219431352102199420738028526412399120111202138513671733191607045092019188863 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS000G031082E2AtanValue : QI := ⟨((1577853003351 : Rat) / 1099511627776), ((1577853003353 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_039f2111c0ac9ffb : q11EdgeS000G031082E2AtanSeries.lo = N3.frac (-3413335921347799806373481561143560919914184238351007369023481339224500299133711333438458575354213364593727679817482720283736113442045814714374265263) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G031082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f63a08dffbf993e8 : q11EdgeS000G031082E2AtanSeries.hi = N3.frac (-3413335921317783591548234013115470963860312722366632587232831200901505844829807553266388431557509172400470634080286660990690184567977565081128166993) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G031082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E2AtanSeries_exact : atser q11EdgeS000G031082E2AtanRatio = q11EdgeS000G031082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G031082E2AtanRatio q11EdgeS000G031082E2AtanDown q11EdgeS000G031082E2AtanUp q11EdgeS000G031082E2AtanH0 q11EdgeS000G031082E2AtanP6 q11EdgeS000G031082E2AtanSeries
    q11EdgeS000G031082E2AtanDown_exact q11EdgeS000G031082E2AtanUp_exact q11EdgeS000G031082E2AtanH0_exact q11EdgeS000G031082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082E2AtanDown = N3.frac (-15072627183) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G031082E2AtanUp = N3.frac (-120581017463) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G031082E2AtanH0 = N3.frac (922204087098760667360889322193738383239361123293515383018379790188064752388134468106348796287009908577366807129853) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0c5b8ec5f03eeead
  have hBridge7 : q11EdgeS000G031082E2AtanP6 = N3.frac (137488851966509816083656167649959275707598902886736059851818081394015409326869775095729800912527337398806604841722614778561) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_4df3af00f5a06015
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-15072627183 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15072627182 rfl
  have hBridge11 : q11EdgeS000G031082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-15072627183 : Int) * (922204087098760667360889322193738383239361123293515383018379790188064752388134468106348796287009908577366807129853 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (-13900038391478479640474961268751786347604066062507254449711487814206461469009559750638999401794915017813563795707340538594099 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanH0) = N3.frac (-13900038391478479640474961268751786347604066062507254449711487814206461469009559750638999401794915017813563795707340538594099) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS000G031082E2AtanDown) = N3.frac (15072627183) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-15072627183) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (15072627183 : Int) * (137488851966509816083656167649959275707598902886736059851818081394015409326869775095729800912527337398806604841722614778561 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (2072318207509878859538846554546381407873346783311595105868828165590343192141049104408993424457337750907864943897287696057176054223663 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS000G031082E2AtanDown) * q11EdgeS000G031082E2AtanP6) = N3.frac (2072318207509878859538846554546381407873346783311595105868828165590343192141049104408993424457337750907864943897287696057176054223663) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2072318207509878859538846554546381407873346783311595105868828165590343192141049104408993424457337750907864943897287696057176054223663 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (2072318207509878859538846554546381407873346783311595105868828165590343192141049104408993424457337750907864943897287696057176054223663 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS000G031082E2AtanDown) * q11EdgeS000G031082E2AtanP6) / (13 : Rat)) = N3.frac (2072318207509878859538846554546381407873346783311595105868828165590343192141049104408993424457337750907864943897287696057176054223663) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-13900038391478479640474961268751786347604066062507254449711487814206461469009559750638999401794915017813563795707340538594099 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (2072318207509878859538846554546381407873346783311595105868828165590343192141049104408993424457337750907864943897287696057176054223663 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-3413335921347799806373481561143560919914184238351007369023481339224500299133711333438458575354213364593727679817482720283736113442045814714374265263 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanH0) - (((-q11EdgeS000G031082E2AtanDown) * q11EdgeS000G031082E2AtanP6) / (13 : Rat))) = N3.frac (-3413335921347799806373481561143560919914184238351007369023481339224500299133711333438458575354213364593727679817482720283736113442045814714374265263) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-13900038391478479640474961268751786347604066062507254449711487814206461469009559750638999401794915017813563795707340538594099 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (2072318207509878859538846554546381407873346783311595105868828165590343192141049104408993424457337750907864943897287696057176054223663 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-3413335921346204121353698954421716008067183524666944892000331410992981301446206769180509967543818439656895529749283664276935201916081789152622044753 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanH0) + (((-q11EdgeS000G031082E2AtanDown) * q11EdgeS000G031082E2AtanP6) / (13 : Rat))) = N3.frac (-3413335921346204121353698954421716008067183524666944892000331410992981301446206769180509967543818439656895529749283664276935201916081789152622044753) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-120581017463 : Int) * 137438953472 - (-15072627183 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS000G031082E2AtanUp - q11EdgeS000G031082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-3413335921346204121353698954421716008067183524666944892000331410992981301446206769180509967543818439656895529749283664276935201916081789152622044753 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-3413335921317783591548234013115470963860312722366632587232831200901505844829807553266388431557509172400470634080286660990690184567977565081128166993 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanH0) + (((-q11EdgeS000G031082E2AtanDown) * q11EdgeS000G031082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G031082E2AtanUp - q11EdgeS000G031082E2AtanDown)) = N3.frac (-3413335921317783591548234013115470963860312722366632587232831200901505844829807553266388431557509172400470634080286660990690184567977565081128166993) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS000G031082E2AtanSeries.lo = N3.frac (-3413335921347799806373481561143560919914184238351007369023481339224500299133711333438458575354213364593727679817482720283736113442045814714374265263) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_039f2111c0ac9ffb
  have hBridge53 : q11EdgeS000G031082E2AtanSeries.hi = N3.frac (-3413335921317783591548234013115470963860312722366632587232831200901505844829807553266388431557509172400470634080286660990690184567977565081128166993) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f63a08dffbf993e8
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-3413335921347799806373481561143560919914184238351007369023481339224500299133711333438458575354213364593727679817482720283736113442045814714374265263 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-3413335921347799806373481561143560919914184238351007369023481339224500299133711333438458575354213364593727679817482720283736113442045814714374265263 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanH0) - (((-q11EdgeS000G031082E2AtanDown) * q11EdgeS000G031082E2AtanP6) / (13 : Rat))) = q11EdgeS000G031082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-3413335921317783591548234013115470963860312722366632587232831200901505844829807553266388431557509172400470634080286660990690184567977565081128166993 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-3413335921317783591548234013115470963860312722366632587232831200901505844829807553266388431557509172400470634080286660990690184567977565081128166993 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS000G031082E2AtanDown * q11EdgeS000G031082E2AtanH0) + (((-q11EdgeS000G031082E2AtanDown) * q11EdgeS000G031082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G031082E2AtanUp - q11EdgeS000G031082E2AtanDown)) = q11EdgeS000G031082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4a5897ccb3641224 : q11EdgeS000G031082E2AtanShifted.lo = N3.frac (404541927458126689045089215921349703356984857857486601778732452110814643128183457567464804312602912482574852159026045148011277169035372749321080954366924797594497) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G031082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_31d724ee49e2ab53 : q11EdgeS000G031082E2AtanShifted.hi = N3.frac (404541927460989258366506543230521010017268050732856052465352885263885777384937770321501715896300794172415700501971827671706809398947063482621572930446803745027199) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G031082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E2AtanShifted_exact : atanS q11EdgeS000G031082E2AtanReduced = q11EdgeS000G031082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G031082E2AtanReduced q11EdgeS000G031082E2AtanRatio q11EdgeS000G031082E2AtanIndex q11EdgeS000G031082E2AtanSeries q11EdgeS000G031082E2AtanShifted
    q11EdgeS000G031082E2AtanIndex_exact q11EdgeS000G031082E2AtanRatio_exact q11EdgeS000G031082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS000G031082E2AtanSeries.lo = N3.frac (-3413335921347799806373481561143560919914184238351007369023481339224500299133711333438458575354213364593727679817482720283736113442045814714374265263) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_039f2111c0ac9ffb
  have hBridge9 : q11EdgeS000G031082E2AtanSeries.hi = N3.frac (-3413335921317783591548234013115470963860312722366632587232831200901505844829807553266388431557509172400470634080286660990690184567977565081128166993) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f63a08dffbf993e8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-3413335921347799806373481561143560919914184238351007369023481339224500299133711333438458575354213364593727679817482720283736113442045814714374265263 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (404541927458126689045089215921349703356984857857486601778732452110814643128183457567464804312602912482574852159026045148011277169035372749321080954366924797594497 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS000G031082E2AtanSeries.lo) = N3.frac (404541927458126689045089215921349703356984857857486601778732452110814643128183457567464804312602912482574852159026045148011277169035372749321080954366924797594497) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-3413335921317783591548234013115470963860312722366632587232831200901505844829807553266388431557509172400470634080286660990690184567977565081128166993 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (404541927460989258366506543230521010017268050732856052465352885263885777384937770321501715896300794172415700501971827671706809398947063482621572930446803745027199 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS000G031082E2AtanSeries.hi) = N3.frac (404541927460989258366506543230521010017268050732856052465352885263885777384937770321501715896300794172415700501971827671706809398947063482621572930446803745027199) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS000G031082E2AtanShifted.lo = N3.frac (404541927458126689045089215921349703356984857857486601778732452110814643128183457567464804312602912482574852159026045148011277169035372749321080954366924797594497) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4a5897ccb3641224
  have hBridge21 : q11EdgeS000G031082E2AtanShifted.hi = N3.frac (404541927460989258366506543230521010017268050732856052465352885263885777384937770321501715896300794172415700501971827671706809398947063482621572930446803745027199) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_31d724ee49e2ab53
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (404541927458126689045089215921349703356984857857486601778732452110814643128183457567464804312602912482574852159026045148011277169035372749321080954366924797594497 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (404541927458126689045089215921349703356984857857486601778732452110814643128183457567464804312602912482574852159026045148011277169035372749321080954366924797594497 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS000G031082E2AtanSeries.lo) = q11EdgeS000G031082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (404541927460989258366506543230521010017268050732856052465352885263885777384937770321501715896300794172415700501971827671706809398947063482621572930446803745027199 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (404541927460989258366506543230521010017268050732856052465352885263885777384937770321501715896300794172415700501971827671706809398947063482621572930446803745027199 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS000G031082E2AtanSeries.hi) = q11EdgeS000G031082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS000G031082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2fb41a5da63bc95c : q11EdgeS000G031082E2AtanPositive.lo = N3.frac (4276601630249341474871638995199271376896021002913245880339117257373644293165284118984273595734471268650389776574244134174917478113287995283029832200969830888721281) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G031082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9505d52f43351115 : q11EdgeS000G031082E2AtanPositive.hi = N3.frac (4276601630252204044207956865239090286703872797525747210222163828168658577570477915936809219431352102199420738028526412399120111202138513671733191607045092019188863) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G031082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E2AtanPositive_exact : atanP q11EdgeS000G031082E2AtanMagnitude = q11EdgeS000G031082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G031082E2AtanMagnitude q11EdgeS000G031082E2AtanReduced q11EdgeS000G031082E2AtanShifted q11EdgeS000G031082E2AtanPositive
    q11EdgeS000G031082E2AtanReduced_exact q11EdgeS000G031082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082E2AtanMagnitude = N3.frac (2025722035863094159049) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (1 : Int) * 276688093550000000000 < (2025722035863094159049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1749033942313094159048 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G031082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G031082E2AtanShifted.lo = N3.frac (404541927458126689045089215921349703356984857857486601778732452110814643128183457567464804312602912482574852159026045148011277169035372749321080954366924797594497) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4a5897ccb3641224
  have hBridge24 : q11EdgeS000G031082E2AtanShifted.hi = N3.frac (404541927460989258366506543230521010017268050732856052465352885263885777384937770321501715896300794172415700501971827671706809398947063482621572930446803745027199) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_31d724ee49e2ab53
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (404541927460989258366506543230521010017268050732856052465352885263885777384937770321501715896300794172415700501971827671706809398947063482621572930446803745027199 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (4276601630249341474871638995199271376896021002913245880339117257373644293165284118984273595734471268650389776574244134174917478113287995283029832200969830888721281 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082E2AtanShifted.hi) = N3.frac (4276601630249341474871638995199271376896021002913245880339117257373644293165284118984273595734471268650389776574244134174917478113287995283029832200969830888721281) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (404541927458126689045089215921349703356984857857486601778732452110814643128183457567464804312602912482574852159026045148011277169035372749321080954366924797594497 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (4276601630252204044207956865239090286703872797525747210222163828168658577570477915936809219431352102199420738028526412399120111202138513671733191607045092019188863 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082E2AtanShifted.lo) = N3.frac (4276601630252204044207956865239090286703872797525747210222163828168658577570477915936809219431352102199420738028526412399120111202138513671733191607045092019188863) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G031082E2AtanPositive.lo = N3.frac (4276601630249341474871638995199271376896021002913245880339117257373644293165284118984273595734471268650389776574244134174917478113287995283029832200969830888721281) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2fb41a5da63bc95c
  have hBridge46 : q11EdgeS000G031082E2AtanPositive.hi = N3.frac (4276601630252204044207956865239090286703872797525747210222163828168658577570477915936809219431352102199420738028526412399120111202138513671733191607045092019188863) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9505d52f43351115
  have hInt47 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (4276601630249341474871638995199271376896021002913245880339117257373644293165284118984273595734471268650389776574244134174917478113287995283029832200969830888721281 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (4276601630249341474871638995199271376896021002913245880339117257373644293165284118984273595734471268650389776574244134174917478113287995283029832200969830888721281 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082E2AtanShifted.hi) = q11EdgeS000G031082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (4276601630252204044207956865239090286703872797525747210222163828168658577570477915936809219431352102199420738028526412399120111202138513671733191607045092019188863 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (4276601630252204044207956865239090286703872797525747210222163828168658577570477915936809219431352102199420738028526412399120111202138513671733191607045092019188863 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082E2AtanShifted.lo) = q11EdgeS000G031082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G031082E2AtanValue_exact : atanI q11EdgeS000G031082E2AtanArgument = q11EdgeS000G031082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G031082E2AtanArgument q11EdgeS000G031082E2AtanMagnitude q11EdgeS000G031082E2AtanPositive q11EdgeS000G031082E2AtanValue
    q11EdgeS000G031082E2AtanMagnitude_exact q11EdgeS000G031082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082E2AtanArgument = N3.frac (2025722035863094159049) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (0 : Int) * 276688093550000000000 ≤ (2025722035863094159049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2025722035863094159049 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G031082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082E2AtanPositive.lo = N3.frac (4276601630249341474871638995199271376896021002913245880339117257373644293165284118984273595734471268650389776574244134174917478113287995283029832200969830888721281) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2fb41a5da63bc95c
  have hBridge10 : q11EdgeS000G031082E2AtanPositive.hi = N3.frac (4276601630252204044207956865239090286703872797525747210222163828168658577570477915936809219431352102199420738028526412399120111202138513671733191607045092019188863) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9505d52f43351115
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1577853003351 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) ≤ (4276601630249341474871638995199271376896021002913245880339117257373644293165284118984273595734471268650389776574244134174917478113287995283029832200969830888721281 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2502473868048571420361639730609302415244510139952608846928384801125606846966880349406517544328321102315918710604855815711632716591899034479903526325380391481901056 rfl
  have hInt13 : (4276601630249341474871638995199271376896021002913245880339117257373644293165284118984273595734471268650389776574244134174917478113287995283029832200969830888721281 : Int) * 1099511627776 < ((1577853003351 : Int)+1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 477634678080949209152080616817073424040717388436021182759512038574135575669710022431505077938978037785501461182909715368940769407177402127072473674619608518098943 rfl
  have hBridge14 : (rdn q11EdgeS000G031082E2AtanPositive.lo) = N3.frac (1577853003351) 1099511627776 := root129_rdn_cert (1577853003351 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1577853003353 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (4276601630252204044207956865239090286703872797525747210222163828168658577570477915936809219431352102199420738028526412399120111202138513671733191607045092019188863 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2669793592515576072486430842279784656113446990237265578081466232952308060350761799153339031451765498234718474899846071818371540897473988446298475450053384300658687 rfl
  have hInt17 : (4276601630252204044207956865239090286703872797525747210222163828168658577570477915936809219431352102199420738028526412399120111202138513671733191607045092019188863 : Int) * 1099511627776 ≤ (1577853003353 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 310314953613944557027289505146591183171780538151364451606430606747434362285828572684683590815533641866701696887919459262201945101602448160677524549946615699341312 rfl
  have hBridge18 : (rup q11EdgeS000G031082E2AtanPositive.hi) = N3.frac (1577853003353) 1099511627776 := root129_rup_cert (1577853003353 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G031082E2AtanValue.lo = N3.frac (1577853003351) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G031082E2AtanValue.hi = N3.frac (1577853003353) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1577853003351 : Int) * 1099511627776 = (1577853003351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G031082E2AtanPositive.lo) = q11EdgeS000G031082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1577853003353 : Int) * 1099511627776 = (1577853003353 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G031082E2AtanPositive.hi) = q11EdgeS000G031082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G031082E2 : EV := ⟨⟨((-756326974451 : Rat) / 1099511627776), ((-756326973737 : Rat) / 1099511627776)⟩, ⟨((-1967803380743 : Rat) / 2199023255552), ((-1967803377223 : Rat) / 2199023255552)⟩, ⟨((1577853003351 : Rat) / 1099511627776), ((1577853003353 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G031082E2AtU_exact : edge q11EdgeS000G031082E2U q11EdgeS000G031082Y = q11EdgeS000G031082E2 := by
  refine q11Edge082_exact q11EdgeS000G031082E2U q11EdgeS000G031082Y q11EdgeS000G031082E2LogArgument q11EdgeS000G031082E2AtanArgument q11EdgeS000G031082E2LogValue q11EdgeS000G031082E2AtanValue q11EdgeS000G031082E2
    q11EdgeS000G031082E2LogArgument_exact q11EdgeS000G031082E2AtanArgument_exact q11EdgeS000G031082E2LogValue_exact q11EdgeS000G031082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082E2U = N3.frac (2025722035863094159049) (5002919711718401005000) := rfl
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
  have hInt18 : (0 : Int) * 5002919711718401005000 ≤ (2025722035863094159049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2025722035863094159049 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G031082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000583942343680201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000583942343680200 rfl
  have hInt22 : (0 : Int) * 1000583942343680201 ≤ (55337618710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55337618710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G031082E2LogValue.lo = N3.frac (-1967803380743) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G031082E2LogValue.hi = N3.frac (-1967803377223) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1967803380743 : Int) * (2199023255552 : Int) = (-1967803380743 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E2LogValue.lo) = N3.frac (-1967803380743) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1967803377223 : Int) * (2199023255552 : Int) = (-1967803377223 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E2LogValue.hi) = N3.frac (-1967803377223) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G031082E2AtanValue.lo = N3.frac (1577853003351) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G031082E2AtanValue.hi = N3.frac (1577853003353) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1967803380743 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4166826636295 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4166826636295) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2200307358345654300455785725952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2025722035863094159049 : Int) * (-4166826636295 : Int) * (2200307358345654300455785725952000 : Int) = (-1688166507352815198376201281216691 : Int) * 5002919711718401005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1688166507352815198376201281216691) (2200307358345654300455785725952000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (55337618710000000 : Int) * (1577853003351 : Int) * (8594950618537712111155412992 : Int) = (682145530311453049196953125 : Int) * 1000583942343680201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G031082Y * q11EdgeS000G031082E2AtanValue.lo) = N3.frac (682145530311453049196953125) (8594950618537712111155412992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2200307358345654300455785725952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2200307358345654300455785725952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1688166507352815198376201281216691 : Int) * 8594950618537712111155412992 + (682145530311453049196953125 : Int) * 2200307358345654300455785725952000) * (2200307358345654300455785725952000 : Int) = (-1513537251593083217781781281216691 : Int) * 2200307358345654300455785725952000 * 8594950618537712111155412992 := rfl
  have hBridge57 : ((q11EdgeS000G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082E2AtanValue.lo)) = N3.frac (-1513537251593083217781781281216691) (2200307358345654300455785725952000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1967803377223 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4166826632775 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4166826632775) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (440061471669130860091157145190400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2025722035863094159049 : Int) * (-4166826632775 : Int) * (440061471669130860091157145190400 : Int) = (-337633301185341377025716598649239 : Int) * 5002919711718401005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E2LogValue.hi) - (1 : Rat))) = N3.frac (-337633301185341377025716598649239) (440061471669130860091157145190400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (55337618710000000 : Int) * (1577853003353 : Int) * (8594950618537712111155412992 : Int) = (682145530312317699489296875 : Int) * 1000583942343680201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G031082Y * q11EdgeS000G031082E2AtanValue.hi) = N3.frac (682145530312317699489296875) (8594950618537712111155412992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (440061471669130860091157145190400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (440061471669130860091157145190400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-337633301185341377025716598649239 : Int) * 8594950618537712111155412992 + (682145530312317699489296875 : Int) * 440061471669130860091157145190400) * (440061471669130860091157145190400 : Int) = (-302707450033350710811864598649239 : Int) * 440061471669130860091157145190400 * 8594950618537712111155412992 := rfl
  have hBridge77 : ((q11EdgeS000G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082E2AtanValue.hi)) = N3.frac (-302707450033350710811864598649239) (440061471669130860091157145190400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2200307358345654300455785725952000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-756326974451 : Int) * 2200307358345654300455785725952000 ≤ (-1513537251593083217781781281216691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1116803761827083939858056461942784 rfl
  have hInt80 : (-1513537251593083217781781281216691 : Int) * 1099511627776 < ((-756326974451 : Int)+1) * 2200307358345654300455785725952000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1083503596518570360597729264009215 rfl
  have hBridge81 : (rdn ((q11EdgeS000G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082E2AtanValue.lo))) = N3.frac (-756326974451) 1099511627776 := root129_rdn_cert (-756326974451 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (440061471669130860091157145190400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-756326973737 : Int)-1) * 440061471669130860091157145190400 < (-302707450033350710811864598649239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112741513210075081917010056052735 rfl
  have hInt84 : (-302707450033350710811864598649239 : Int) * 1099511627776 ≤ (-756326973737 : Int) * 440061471669130860091157145190400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327319958459055778174147089137664 rfl
  have hBridge85 : (rup ((q11EdgeS000G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082E2AtanValue.hi))) = N3.frac (-756326973737) 1099511627776 := root129_rup_cert (-756326973737 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G031082E2.g.lo = N3.frac (-756326974451) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-756326974451 : Int) * 1099511627776 = (-756326974451 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082E2AtanValue.lo))) = q11EdgeS000G031082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G031082E2.g.hi = N3.frac (-756326973737) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-756326973737 : Int) * 1099511627776 = (-756326973737 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082E2AtanValue.hi))) = q11EdgeS000G031082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G031082E2.l.lo = N3.frac (-1967803380743) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1967803380743 : Int) * 2199023255552 = (-1967803380743 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E2LogValue.lo) = q11EdgeS000G031082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G031082E2.l.hi = N3.frac (-1967803377223) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1967803377223 : Int) * 2199023255552 = (-1967803377223 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E2LogValue.hi) = q11EdgeS000G031082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G031082E2.a.lo = N3.frac (1577853003351) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1577853003351 : Int) * 1099511627776 = (1577853003351 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G031082E2AtanValue.lo = q11EdgeS000G031082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G031082E2.a.hi = N3.frac (1577853003353) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1577853003353 : Int) * 1099511627776 = (1577853003353 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G031082E2AtanValue.hi = q11EdgeS000G031082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G031082E2_exact : edge (q11EdgeS000G031082X - 2) q11EdgeS000G031082Y = q11EdgeS000G031082E2 := by
  rw [q11EdgeS000G031082E2U_exact]
  exact q11EdgeS000G031082E2AtU_exact

end Li2Lean.P0.Q11Data
end
