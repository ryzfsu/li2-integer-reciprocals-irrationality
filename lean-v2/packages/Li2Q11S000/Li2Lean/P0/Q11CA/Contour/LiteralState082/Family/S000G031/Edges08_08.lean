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
def q11EdgeS000G031082P08U : Rat := ((5777911819651894912799 : Rat) / 5002919711718401005000)
def q11EdgeS000G031082P08LogArgument : Rat := ((33460821296785404955842099920095215814014401 : Rat) / 25029205641900528618149519113985010025000000)
def q11EdgeS000G031082P08AtanArgument : Rat := ((5777911819651894912799 : Rat) / 276688093550000000000)
theorem q11EdgeS000G031082P08U_exact : q11EdgeS000G031082X - pinnedEdge 8 = q11EdgeS000G031082P08U := by
  have hBridge1 : q11EdgeS000G031082X = N3.frac (12031561459299896169049) (5002919711718401005000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031561459299896169049 : Int) * 32 - (40 : Int) * 5002919711718401005000) * (5002919711718401005000 : Int) = (5777911819651894912799 : Int) * 5002919711718401005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G031082X - pinnedEdge 8) = N3.frac (5777911819651894912799) (5002919711718401005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G031082P08U = N3.frac (5777911819651894912799) (5002919711718401005000) := rfl
  have hInt9 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5777911819651894912799 : Int) * 5002919711718401005000 = (5777911819651894912799 : Int) * 5002919711718401005000 := rfl
  have hBridge12 : (q11EdgeS000G031082X - pinnedEdge 8) = q11EdgeS000G031082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G031082P08LogArgument_exact : q11EdgeS000G031082P08U ^ 2 + q11EdgeS000G031082Y ^ 2 = q11EdgeS000G031082P08LogArgument := by
  have hBridge1 : q11EdgeS000G031082P08U = N3.frac (5777911819651894912799) (5002919711718401005000) := rfl
  have hInt2 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5777911819651894912799 : Int) * (5777911819651894912799 : Int) * (25029205641900528618149519113985010025000000 : Int) = (33384264995673071404239599920095215814014401 : Int) * 5002919711718401005000 * 5002919711718401005000 := rfl
  have hBridge6 : (q11EdgeS000G031082P08U * q11EdgeS000G031082P08U) = N3.frac (33384264995673071404239599920095215814014401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P08U ^ 2) = (q11EdgeS000G031082P08U * q11EdgeS000G031082P08U) := pow_two q11EdgeS000G031082P08U
  have hBridge8 : (q11EdgeS000G031082P08U ^ 2) = N3.frac (33384264995673071404239599920095215814014401) (25029205641900528618149519113985010025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33384264995673071404239599920095215814014401 : Int) * 1001168225676021144725980764559400401 + (3062252044493342064100000000000000 : Int) * 25029205641900528618149519113985010025000000) * (25029205641900528618149519113985010025000000 : Int) = (33460821296785404955842099920095215814014401 : Int) * 25029205641900528618149519113985010025000000 * 1001168225676021144725980764559400401 := rfl
  have hBridge21 : ((q11EdgeS000G031082P08U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = N3.frac (33460821296785404955842099920095215814014401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G031082P08LogArgument = N3.frac (33460821296785404955842099920095215814014401) (25029205641900528618149519113985010025000000) := rfl
  have hInt23 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33460821296785404955842099920095215814014401 : Int) * 25029205641900528618149519113985010025000000 = (33460821296785404955842099920095215814014401 : Int) * 25029205641900528618149519113985010025000000 := rfl
  have hBridge26 : ((q11EdgeS000G031082P08U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = q11EdgeS000G031082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G031082P08AtanArgument_exact : q11EdgeS000G031082P08U / q11EdgeS000G031082Y = q11EdgeS000G031082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G031082P08U = N3.frac (5777911819651894912799) (5002919711718401005000) := rfl
  have hBridge2 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55337618710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5777911819651894912799 : Int) * 1000583942343680201 * (276688093550000000000 : Int) = (5777911819651894912799 : Int) * 5002919711718401005000 * (55337618710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G031082P08U / q11EdgeS000G031082Y) = N3.frac (5777911819651894912799) (276688093550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G031082P08AtanArgument = N3.frac (5777911819651894912799) (276688093550000000000) := rfl
  have hInt10 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5777911819651894912799 : Int) * 276688093550000000000 = (5777911819651894912799 : Int) * 276688093550000000000 := rfl
  have hBridge13 : (q11EdgeS000G031082P08U / q11EdgeS000G031082Y) = q11EdgeS000G031082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G031082P08LogK : Int := 1
def q11EdgeS000G031082P08LogDown : Rat := ((734952651257 : Rat) / 1099511627776)
def q11EdgeS000G031082P08LogUp : Rat := ((367476325629 : Rat) / 549755813888)
def q11EdgeS000G031082P08LogY : Rat := ((-364558976519 : Rat) / 1834464279033)
theorem q11EdgeS000G031082P08LogK_exact : logRed q11EdgeS000G031082P08LogArgument = q11EdgeS000G031082P08LogK := by
  have hBridge1 : q11EdgeS000G031082P08LogArgument = N3.frac (33460821296785404955842099920095215814014401) (25029205641900528618149519113985010025000000) := rfl
  have hInt2 : (25029205641900528618149519113985010025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9466031037169894753036725894499042709345601 : Int) * 33460821296785404955842099920095215814014401 + (-12654863180888193780375749875708389312959660 : Int) * 25029205641900528618149519113985010025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G031082P08LogArgument.num = (33460821296785404955842099920095215814014401 : Int) ∧ q11EdgeS000G031082P08LogArgument.den = (25029205641900528618149519113985010025000000 : Nat) := N3.canonical hInt2 (9466031037169894753036725894499042709345601) (-12654863180888193780375749875708389312959660) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33460821296785404955842099920095215814014401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33460821296785404955842099920095215814014401 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33460821296785404955842099920095215814014401 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25029205641900528618149519113985010025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25029205641900528618149519113985010025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25029205641900528618149519113985010025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33460821296785404955842099920095215814014401 : Int) * 1 * (25029205641900528618149519113985010025000000 : Int) = (33460821296785404955842099920095215814014401 : Int) * 25029205641900528618149519113985010025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G031082P08LogArgument / pow2z (0 : Int)) = N3.frac (33460821296785404955842099920095215814014401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25029205641900528618149519113985010025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25029205641900528618149519113985010024999999 rfl
  have hInt41 : (4 : Int) * 25029205641900528618149519113985010025000000 < (33460821296785404955842099920095215814014401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265641322754100394928223304345607342043202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G031082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G031082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G031082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33460821296785404955842099920095215814014401 : Int) - (Nat.log2 25029205641900528618149519113985010025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G031082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G031082P08LogDown_exact : rdn (q11EdgeS000G031082P08LogArgument / pow2z q11EdgeS000G031082P08LogK) = q11EdgeS000G031082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G031082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G031082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P08LogArgument = N3.frac (33460821296785404955842099920095215814014401) (25029205641900528618149519113985010025000000) := rfl
  have hInt10 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50058411283801057236299038227970020050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33460821296785404955842099920095215814014401 : Int) * 1 * (50058411283801057236299038227970020050000000 : Int) = (33460821296785404955842099920095215814014401 : Int) * 25029205641900528618149519113985010025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P08LogArgument / pow2z q11EdgeS000G031082P08LogK) = N3.frac (33460821296785404955842099920095215814014401) (50058411283801057236299038227970020050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50058411283801057236299038227970020050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734952651257 : Int) * 50058411283801057236299038227970020050000000 ≤ (33460821296785404955842099920095215814014401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7455726799701399848168863718043213765602176 rfl
  have hInt18 : (33460821296785404955842099920095215814014401 : Int) * 1099511627776 < ((734952651257 : Int)+1) * 50058411283801057236299038227970020050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42602684484099657388130174509926806284397823 rfl
  have hBridge19 : (rdn (q11EdgeS000G031082P08LogArgument / pow2z q11EdgeS000G031082P08LogK)) = N3.frac (734952651257) 1099511627776 := root129_rdn_cert (734952651257 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082P08LogDown = N3.frac (734952651257) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734952651257 : Int) * 1099511627776 = (734952651257 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G031082P08LogArgument / pow2z q11EdgeS000G031082P08LogK)) = q11EdgeS000G031082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082P08LogUp_exact : rup (q11EdgeS000G031082P08LogArgument / pow2z q11EdgeS000G031082P08LogK) = q11EdgeS000G031082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G031082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G031082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P08LogArgument = N3.frac (33460821296785404955842099920095215814014401) (25029205641900528618149519113985010025000000) := rfl
  have hInt10 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50058411283801057236299038227970020050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33460821296785404955842099920095215814014401 : Int) * 1 * (50058411283801057236299038227970020050000000 : Int) = (33460821296785404955842099920095215814014401 : Int) * 25029205641900528618149519113985010025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P08LogArgument / pow2z q11EdgeS000G031082P08LogK) = N3.frac (33460821296785404955842099920095215814014401) (50058411283801057236299038227970020050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50058411283801057236299038227970020050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734952651258 : Int)-1) * 50058411283801057236299038227970020050000000 < (33460821296785404955842099920095215814014401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7455726799701399848168863718043213765602175 rfl
  have hInt18 : (33460821296785404955842099920095215814014401 : Int) * 1099511627776 ≤ (734952651258 : Int) * 50058411283801057236299038227970020050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42602684484099657388130174509926806284397824 rfl
  have hBridge19 : (rup (q11EdgeS000G031082P08LogArgument / pow2z q11EdgeS000G031082P08LogK)) = N3.frac (734952651258) 1099511627776 := root129_rup_cert (734952651258 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082P08LogUp = N3.frac (367476325629) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734952651258 : Int) * 549755813888 = (367476325629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G031082P08LogArgument / pow2z q11EdgeS000G031082P08LogK)) = q11EdgeS000G031082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082P08LogY_exact : logCoordinate q11EdgeS000G031082P08LogDown = q11EdgeS000G031082P08LogY := by
  have hBridge1 : q11EdgeS000G031082P08LogDown = N3.frac (734952651257) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((734952651257 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364558976519 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G031082P08LogDown - (1 : Rat)) = N3.frac (-364558976519) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((734952651257 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834464279033 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G031082P08LogDown + (1 : Rat)) = N3.frac (1834464279033) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364558976519 : Int) * 1099511627776 * (1834464279033 : Int) = (-364558976519 : Int) * 1099511627776 * (1834464279033 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G031082P08LogDown - (1 : Rat)) / (q11EdgeS000G031082P08LogDown + (1 : Rat))) = N3.frac (-364558976519) (1834464279033) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G031082P08LogDown = ((q11EdgeS000G031082P08LogDown - (1 : Rat)) / (q11EdgeS000G031082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G031082P08LogDown = N3.frac (-364558976519) (1834464279033) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G031082P08LogY = N3.frac (-364558976519) (1834464279033) := rfl
  have hInt23 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364558976519 : Int) * 1834464279033 = (-364558976519 : Int) * 1834464279033 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G031082P08LogDown = q11EdgeS000G031082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G031082P08LogH0 : Rat := ((168411118052147628444039732311828368134208283479550027851913418581645023778419286238761449518422723457137790446500320199570508 : Rat) / 166170269711052712000063559355714681083713091013517769292683161039664738518656353373891611076967331942303497259432129666762865)
def q11EdgeS000G031082P08LogH1 : Rat := ((16860749346592367814627515266952247158527594206671714581870111977696724483748426030220587558254229963 : Rat) / 49378148985695579600029922462673842716032794717546472189215639556633652184356541306694610311173662785)
def q11EdgeS000G031082P08LogH2 : Rat := ((3019989047156672563436924547182669890199548569733351004209579209240769198688 : Rat) / 14672911113963089004499139188951042750508390290770292420683197403759544738065)
def q11EdgeS000G031082P08LogH3 : Rat := ((128524811936817268679192991601641158965415694041815 : Rat) / 872022645565877449501465365082860717146601011599917)
def q11EdgeS000G031082P08LogH4 : Rat := ((4245997814197104050864692 : Rat) / 37017851101528709317565979)
def q11EdgeS000G031082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082P08LogP1 : Rat := ((132903247360580793357361 : Rat) / 3365259191048064483415089)
def q11EdgeS000G031082P08LogP2 : Rat := ((17663273158987725616077125040557874662252884321 : Rat) / 11324969422933473370148900845231957365540272877921)
def q11EdgeS000G031082P08LogP3 : Rat := ((2347506361846453016477299459595664144203889751104845129180799546836881 : Rat) / 38111457438865166245452309581691020131190624131870889404371941308466349969)
def q11EdgeS000G031082P08LogP4 : Rat := ((311991218689016227688823793866046073946993426611126809475066637997528765434269899483807631041 : Rat) / 128254932430378128831246551851100890171513752513107719971988674173074421258068938458947039769282241)
def q11EdgeS000G031082P08LogP5 : Rat := ((41464646111755381050951373487486375251750721202382580072985647242503480719927977817796564964984661936648174349442801 : Rat) / 431611090158578472727437816508349820996657379255890309851125093609518801347159359412705483316798264785203888985537999134449)
def q11EdgeS000G031082P08LogP6 : Rat := ((5510786118909570002652679296108887523524159828221857263755203194633112754262718125609265387274579865273635554068459136941719526412421808161 : Rat) / 1452483188114431016925448427995103841583288160964838906624087370305820898739293005052091957769126429287406568394209823572059317451128721197586300961)
theorem q11EdgeS000G031082P08LogH6_exact : hsum (q11EdgeS000G031082P08LogY ^ 2) 6 0 = q11EdgeS000G031082P08LogH6 := by
  have hBridge1 : q11EdgeS000G031082P08LogY = N3.frac (-364558976519) (1834464279033) := rfl
  have hInt2 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364558976519 : Int) * (-364558976519 : Int) * (3365259191048064483415089 : Int) = (132903247360580793357361 : Int) * 1834464279033 * 1834464279033 := rfl
  have hBridge6 : (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) = N3.frac (132903247360580793357361) (3365259191048064483415089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P08LogY ^ 2) = (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) := pow_two q11EdgeS000G031082P08LogY
  have hBridge8 : (q11EdgeS000G031082P08LogY ^ 2) = N3.frac (132903247360580793357361) (3365259191048064483415089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G031082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G031082P08LogH5_exact : hsum (q11EdgeS000G031082P08LogY ^ 2) 5 1 = q11EdgeS000G031082P08LogH5 := by
  have hBridge1 : q11EdgeS000G031082P08LogY = N3.frac (-364558976519) (1834464279033) := rfl
  have hInt2 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364558976519 : Int) * (-364558976519 : Int) * (3365259191048064483415089 : Int) = (132903247360580793357361 : Int) * 1834464279033 * 1834464279033 := rfl
  have hBridge6 : (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) = N3.frac (132903247360580793357361) (3365259191048064483415089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P08LogY ^ 2) = (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) := pow_two q11EdgeS000G031082P08LogY
  have hBridge8 : (q11EdgeS000G031082P08LogY ^ 2) = N3.frac (132903247360580793357361) (3365259191048064483415089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132903247360580793357361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3365259191048064483415089 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G031082P08LogY ^ 2) * q11EdgeS000G031082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082P08LogY ^ 2) * q11EdgeS000G031082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082P08LogY ^ 2) * q11EdgeS000G031082P08LogH6)) = q11EdgeS000G031082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P08LogY ^ 2) 5 0 q11EdgeS000G031082P08LogH6 q11EdgeS000G031082P08LogH5 q11EdgeS000G031082P08LogH6_exact hBridge32
theorem q11EdgeS000G031082P08LogH4_exact : hsum (q11EdgeS000G031082P08LogY ^ 2) 4 2 = q11EdgeS000G031082P08LogH4 := by
  have hBridge1 : q11EdgeS000G031082P08LogY = N3.frac (-364558976519) (1834464279033) := rfl
  have hInt2 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364558976519 : Int) * (-364558976519 : Int) * (3365259191048064483415089 : Int) = (132903247360580793357361 : Int) * 1834464279033 * 1834464279033 := rfl
  have hBridge6 : (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) = N3.frac (132903247360580793357361) (3365259191048064483415089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P08LogY ^ 2) = (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) := pow_two q11EdgeS000G031082P08LogY
  have hBridge8 : (q11EdgeS000G031082P08LogY ^ 2) = N3.frac (132903247360580793357361) (3365259191048064483415089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P08LogH4 = N3.frac (4245997814197104050864692) (37017851101528709317565979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37017851101528709317565979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132903247360580793357361 : Int) * (1 : Int) * (37017851101528709317565979 : Int) = (132903247360580793357361 : Int) * 3365259191048064483415089 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G031082P08LogY ^ 2) * q11EdgeS000G031082P08LogH5) = N3.frac (132903247360580793357361) (37017851101528709317565979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37017851101528709317565979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37017851101528709317565979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37017851101528709317565979 + (132903247360580793357361 : Int) * 9) * (37017851101528709317565979 : Int) = (4245997814197104050864692 : Int) * 9 * 37017851101528709317565979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082P08LogY ^ 2) * q11EdgeS000G031082P08LogH5)) = N3.frac (4245997814197104050864692) (37017851101528709317565979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37017851101528709317565979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37017851101528709317565979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4245997814197104050864692 : Int) * 37017851101528709317565979 = (4245997814197104050864692 : Int) * 37017851101528709317565979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082P08LogY ^ 2) * q11EdgeS000G031082P08LogH5)) = q11EdgeS000G031082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P08LogY ^ 2) 4 1 q11EdgeS000G031082P08LogH5 q11EdgeS000G031082P08LogH4 q11EdgeS000G031082P08LogH5_exact hBridge32
theorem q11EdgeS000G031082P08LogH3_exact : hsum (q11EdgeS000G031082P08LogY ^ 2) 3 3 = q11EdgeS000G031082P08LogH3 := by
  have hBridge1 : q11EdgeS000G031082P08LogY = N3.frac (-364558976519) (1834464279033) := rfl
  have hInt2 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364558976519 : Int) * (-364558976519 : Int) * (3365259191048064483415089 : Int) = (132903247360580793357361 : Int) * 1834464279033 * 1834464279033 := rfl
  have hBridge6 : (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) = N3.frac (132903247360580793357361) (3365259191048064483415089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P08LogY ^ 2) = (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) := pow_two q11EdgeS000G031082P08LogY
  have hBridge8 : (q11EdgeS000G031082P08LogY ^ 2) = N3.frac (132903247360580793357361) (3365259191048064483415089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P08LogH3 = N3.frac (128524811936817268679192991601641158965415694041815) (872022645565877449501465365082860717146601011599917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P08LogH4 = N3.frac (4245997814197104050864692) (37017851101528709317565979) := rfl
  have hInt19 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37017851101528709317565979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124574663652268207071637909297551531020943001657131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132903247360580793357361 : Int) * (4245997814197104050864692 : Int) * (124574663652268207071637909297551531020943001657131 : Int) = (564306897792723086793583186298518277781813197812 : Int) * 3365259191048064483415089 * 37017851101528709317565979 := rfl
  have hBridge23 : ((q11EdgeS000G031082P08LogY ^ 2) * q11EdgeS000G031082P08LogH4) = N3.frac (564306897792723086793583186298518277781813197812) (124574663652268207071637909297551531020943001657131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124574663652268207071637909297551531020943001657131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (872022645565877449501465365082860717146601011599917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124574663652268207071637909297551531020943001657131 + (564306897792723086793583186298518277781813197812 : Int) * 7) * (872022645565877449501465365082860717146601011599917 : Int) = (128524811936817268679192991601641158965415694041815 : Int) * 7 * 124574663652268207071637909297551531020943001657131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082P08LogY ^ 2) * q11EdgeS000G031082P08LogH4)) = N3.frac (128524811936817268679192991601641158965415694041815) (872022645565877449501465365082860717146601011599917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (872022645565877449501465365082860717146601011599917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (872022645565877449501465365082860717146601011599917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128524811936817268679192991601641158965415694041815 : Int) * 872022645565877449501465365082860717146601011599917 = (128524811936817268679192991601641158965415694041815 : Int) * 872022645565877449501465365082860717146601011599917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082P08LogY ^ 2) * q11EdgeS000G031082P08LogH4)) = q11EdgeS000G031082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P08LogY ^ 2) 3 2 q11EdgeS000G031082P08LogH4 q11EdgeS000G031082P08LogH3 q11EdgeS000G031082P08LogH4_exact hBridge32
theorem q11EdgeS000G031082P08LogH2_exact : hsum (q11EdgeS000G031082P08LogY ^ 2) 2 4 = q11EdgeS000G031082P08LogH2 := by
  have hBridge1 : q11EdgeS000G031082P08LogY = N3.frac (-364558976519) (1834464279033) := rfl
  have hInt2 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364558976519 : Int) * (-364558976519 : Int) * (3365259191048064483415089 : Int) = (132903247360580793357361 : Int) * 1834464279033 * 1834464279033 := rfl
  have hBridge6 : (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) = N3.frac (132903247360580793357361) (3365259191048064483415089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P08LogY ^ 2) = (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) := pow_two q11EdgeS000G031082P08LogY
  have hBridge8 : (q11EdgeS000G031082P08LogY ^ 2) = N3.frac (132903247360580793357361) (3365259191048064483415089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P08LogH2 = N3.frac (3019989047156672563436924547182669890199548569733351004209579209240769198688) (14672911113963089004499139188951042750508390290770292420683197403759544738065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P08LogH3 = N3.frac (128524811936817268679192991601641158965415694041815) (872022645565877449501465365082860717146601011599917) := rfl
  have hInt19 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (872022645565877449501465365082860717146601011599917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2934582222792617800899827837790208550101678058154058484136639480751908947613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132903247360580793357361 : Int) * (128524811936817268679192991601641158965415694041815 : Int) * (2934582222792617800899827837790208550101678058154058484136639480751908947613 : Int) = (17081364872810952507419341878492268019574102315858504014587945697772050215 : Int) * 3365259191048064483415089 * 872022645565877449501465365082860717146601011599917 := rfl
  have hBridge23 : ((q11EdgeS000G031082P08LogY ^ 2) * q11EdgeS000G031082P08LogH3) = N3.frac (17081364872810952507419341878492268019574102315858504014587945697772050215) (2934582222792617800899827837790208550101678058154058484136639480751908947613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2934582222792617800899827837790208550101678058154058484136639480751908947613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14672911113963089004499139188951042750508390290770292420683197403759544738065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2934582222792617800899827837790208550101678058154058484136639480751908947613 + (17081364872810952507419341878492268019574102315858504014587945697772050215 : Int) * 5) * (14672911113963089004499139188951042750508390290770292420683197403759544738065 : Int) = (3019989047156672563436924547182669890199548569733351004209579209240769198688 : Int) * 5 * 2934582222792617800899827837790208550101678058154058484136639480751908947613 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082P08LogY ^ 2) * q11EdgeS000G031082P08LogH3)) = N3.frac (3019989047156672563436924547182669890199548569733351004209579209240769198688) (14672911113963089004499139188951042750508390290770292420683197403759544738065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14672911113963089004499139188951042750508390290770292420683197403759544738065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14672911113963089004499139188951042750508390290770292420683197403759544738065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3019989047156672563436924547182669890199548569733351004209579209240769198688 : Int) * 14672911113963089004499139188951042750508390290770292420683197403759544738065 = (3019989047156672563436924547182669890199548569733351004209579209240769198688 : Int) * 14672911113963089004499139188951042750508390290770292420683197403759544738065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082P08LogY ^ 2) * q11EdgeS000G031082P08LogH3)) = q11EdgeS000G031082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P08LogY ^ 2) 2 3 q11EdgeS000G031082P08LogH3 q11EdgeS000G031082P08LogH2 q11EdgeS000G031082P08LogH3_exact hBridge32
theorem q11EdgeS000G031082P08LogH1_exact : hsum (q11EdgeS000G031082P08LogY ^ 2) 1 5 = q11EdgeS000G031082P08LogH1 := by
  have hBridge1 : q11EdgeS000G031082P08LogY = N3.frac (-364558976519) (1834464279033) := rfl
  have hInt2 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364558976519 : Int) * (-364558976519 : Int) * (3365259191048064483415089 : Int) = (132903247360580793357361 : Int) * 1834464279033 * 1834464279033 := rfl
  have hBridge6 : (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) = N3.frac (132903247360580793357361) (3365259191048064483415089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P08LogY ^ 2) = (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) := pow_two q11EdgeS000G031082P08LogY
  have hBridge8 : (q11EdgeS000G031082P08LogY ^ 2) = N3.frac (132903247360580793357361) (3365259191048064483415089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P08LogH1 = N3.frac (16860749346592367814627515266952247158527594206671714581870111977696724483748426030220587558254229963) (49378148985695579600029922462673842716032794717546472189215639556633652184356541306694610311173662785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P08LogH2 = N3.frac (3019989047156672563436924547182669890199548569733351004209579209240769198688) (14672911113963089004499139188951042750508390290770292420683197403759544738065) := rfl
  have hInt19 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14672911113963089004499139188951042750508390290770292420683197403759544738065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49378148985695579600029922462673842716032794717546472189215639556633652184356541306694610311173662785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132903247360580793357361 : Int) * (3019989047156672563436924547182669890199548569733351004209579209240769198688 : Int) * (49378148985695579600029922462673842716032794717546472189215639556633652184356541306694610311173662785 : Int) = (401366351360507947950874446060966253183329300822890518798232125485507088962912261322384121196342368 : Int) * 3365259191048064483415089 * 14672911113963089004499139188951042750508390290770292420683197403759544738065 := rfl
  have hBridge23 : ((q11EdgeS000G031082P08LogY ^ 2) * q11EdgeS000G031082P08LogH2) = N3.frac (401366351360507947950874446060966253183329300822890518798232125485507088962912261322384121196342368) (49378148985695579600029922462673842716032794717546472189215639556633652184356541306694610311173662785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49378148985695579600029922462673842716032794717546472189215639556633652184356541306694610311173662785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49378148985695579600029922462673842716032794717546472189215639556633652184356541306694610311173662785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49378148985695579600029922462673842716032794717546472189215639556633652184356541306694610311173662785 + (401366351360507947950874446060966253183329300822890518798232125485507088962912261322384121196342368 : Int) * 3) * (49378148985695579600029922462673842716032794717546472189215639556633652184356541306694610311173662785 : Int) = (16860749346592367814627515266952247158527594206671714581870111977696724483748426030220587558254229963 : Int) * 3 * 49378148985695579600029922462673842716032794717546472189215639556633652184356541306694610311173662785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082P08LogY ^ 2) * q11EdgeS000G031082P08LogH2)) = N3.frac (16860749346592367814627515266952247158527594206671714581870111977696724483748426030220587558254229963) (49378148985695579600029922462673842716032794717546472189215639556633652184356541306694610311173662785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49378148985695579600029922462673842716032794717546472189215639556633652184356541306694610311173662785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49378148985695579600029922462673842716032794717546472189215639556633652184356541306694610311173662785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16860749346592367814627515266952247158527594206671714581870111977696724483748426030220587558254229963 : Int) * 49378148985695579600029922462673842716032794717546472189215639556633652184356541306694610311173662785 = (16860749346592367814627515266952247158527594206671714581870111977696724483748426030220587558254229963 : Int) * 49378148985695579600029922462673842716032794717546472189215639556633652184356541306694610311173662785 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082P08LogY ^ 2) * q11EdgeS000G031082P08LogH2)) = q11EdgeS000G031082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P08LogY ^ 2) 1 4 q11EdgeS000G031082P08LogH2 q11EdgeS000G031082P08LogH1 q11EdgeS000G031082P08LogH2_exact hBridge32
theorem q11EdgeS000G031082P08LogH0_exact : hsum (q11EdgeS000G031082P08LogY ^ 2) 0 6 = q11EdgeS000G031082P08LogH0 := by
  have hBridge1 : q11EdgeS000G031082P08LogY = N3.frac (-364558976519) (1834464279033) := rfl
  have hInt2 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364558976519 : Int) * (-364558976519 : Int) * (3365259191048064483415089 : Int) = (132903247360580793357361 : Int) * 1834464279033 * 1834464279033 := rfl
  have hBridge6 : (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) = N3.frac (132903247360580793357361) (3365259191048064483415089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P08LogY ^ 2) = (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) := pow_two q11EdgeS000G031082P08LogY
  have hBridge8 : (q11EdgeS000G031082P08LogY ^ 2) = N3.frac (132903247360580793357361) (3365259191048064483415089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P08LogH0 = N3.frac (168411118052147628444039732311828368134208283479550027851913418581645023778419286238761449518422723457137790446500320199570508) (166170269711052712000063559355714681083713091013517769292683161039664738518656353373891611076967331942303497259432129666762865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P08LogH1 = N3.frac (16860749346592367814627515266952247158527594206671714581870111977696724483748426030220587558254229963) (49378148985695579600029922462673842716032794717546472189215639556633652184356541306694610311173662785) := rfl
  have hInt19 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49378148985695579600029922462673842716032794717546472189215639556633652184356541306694610311173662785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166170269711052712000063559355714681083713091013517769292683161039664738518656353373891611076967331942303497259432129666762865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132903247360580793357361 : Int) * (16860749346592367814627515266952247158527594206671714581870111977696724483748426030220587558254229963 : Int) * (166170269711052712000063559355714681083713091013517769292683161039664738518656353373891611076967331942303497259432129666762865 : Int) = (2240848341094916443976172956113687050495192466032258559230257541980285259762932864869838441455391514834293187068190532807643 : Int) * 3365259191048064483415089 * 49378148985695579600029922462673842716032794717546472189215639556633652184356541306694610311173662785 := rfl
  have hBridge23 : ((q11EdgeS000G031082P08LogY ^ 2) * q11EdgeS000G031082P08LogH1) = N3.frac (2240848341094916443976172956113687050495192466032258559230257541980285259762932864869838441455391514834293187068190532807643) (166170269711052712000063559355714681083713091013517769292683161039664738518656353373891611076967331942303497259432129666762865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166170269711052712000063559355714681083713091013517769292683161039664738518656353373891611076967331942303497259432129666762865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (166170269711052712000063559355714681083713091013517769292683161039664738518656353373891611076967331942303497259432129666762865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 166170269711052712000063559355714681083713091013517769292683161039664738518656353373891611076967331942303497259432129666762865 + (2240848341094916443976172956113687050495192466032258559230257541980285259762932864869838441455391514834293187068190532807643 : Int) * 1) * (166170269711052712000063559355714681083713091013517769292683161039664738518656353373891611076967331942303497259432129666762865 : Int) = (168411118052147628444039732311828368134208283479550027851913418581645023778419286238761449518422723457137790446500320199570508 : Int) * 1 * 166170269711052712000063559355714681083713091013517769292683161039664738518656353373891611076967331942303497259432129666762865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082P08LogY ^ 2) * q11EdgeS000G031082P08LogH1)) = N3.frac (168411118052147628444039732311828368134208283479550027851913418581645023778419286238761449518422723457137790446500320199570508) (166170269711052712000063559355714681083713091013517769292683161039664738518656353373891611076967331942303497259432129666762865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (166170269711052712000063559355714681083713091013517769292683161039664738518656353373891611076967331942303497259432129666762865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (166170269711052712000063559355714681083713091013517769292683161039664738518656353373891611076967331942303497259432129666762865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168411118052147628444039732311828368134208283479550027851913418581645023778419286238761449518422723457137790446500320199570508 : Int) * 166170269711052712000063559355714681083713091013517769292683161039664738518656353373891611076967331942303497259432129666762865 = (168411118052147628444039732311828368134208283479550027851913418581645023778419286238761449518422723457137790446500320199570508 : Int) * 166170269711052712000063559355714681083713091013517769292683161039664738518656353373891611076967331942303497259432129666762865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082P08LogY ^ 2) * q11EdgeS000G031082P08LogH1)) = q11EdgeS000G031082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P08LogY ^ 2) 0 5 q11EdgeS000G031082P08LogH1 q11EdgeS000G031082P08LogH0 q11EdgeS000G031082P08LogH1_exact hBridge32
theorem q11EdgeS000G031082P08LogP0_exact : (q11EdgeS000G031082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G031082P08LogP0 := by
  have hBridge1 : q11EdgeS000G031082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G031082P08LogP1_exact : (q11EdgeS000G031082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G031082P08LogP1 := by
  have hBridge1 : q11EdgeS000G031082P08LogP1 = N3.frac (132903247360580793357361) (3365259191048064483415089) := rfl
  have hBridge2 : q11EdgeS000G031082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082P08LogY = N3.frac (-364558976519) (1834464279033) := rfl
  have hInt4 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364558976519 : Int) * (-364558976519 : Int) * (3365259191048064483415089 : Int) = (132903247360580793357361 : Int) * 1834464279033 * 1834464279033 := rfl
  have hBridge8 : (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) = N3.frac (132903247360580793357361) (3365259191048064483415089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P08LogY ^ 2) = (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) := pow_two q11EdgeS000G031082P08LogY
  have hBridge10 : (q11EdgeS000G031082P08LogY ^ 2) = N3.frac (132903247360580793357361) (3365259191048064483415089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132903247360580793357361 : Int) * (3365259191048064483415089 : Int) = (132903247360580793357361 : Int) * 1 * 3365259191048064483415089 := rfl
  have hBridge15 : (q11EdgeS000G031082P08LogP0 * (q11EdgeS000G031082P08LogY ^ 2)) = N3.frac (132903247360580793357361) (3365259191048064483415089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132903247360580793357361 : Int) * 3365259191048064483415089 = (132903247360580793357361 : Int) * 3365259191048064483415089 := rfl
  have hBridge19 : (q11EdgeS000G031082P08LogP0 * (q11EdgeS000G031082P08LogY ^ 2)) = q11EdgeS000G031082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P08LogY ^ 2) 0 q11EdgeS000G031082P08LogP0 q11EdgeS000G031082P08LogP1 q11EdgeS000G031082P08LogP0_exact hBridge19
theorem q11EdgeS000G031082P08LogP2_exact : (q11EdgeS000G031082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G031082P08LogP2 := by
  have hBridge1 : q11EdgeS000G031082P08LogP2 = N3.frac (17663273158987725616077125040557874662252884321) (11324969422933473370148900845231957365540272877921) := rfl
  have hBridge2 : q11EdgeS000G031082P08LogP1 = N3.frac (132903247360580793357361) (3365259191048064483415089) := rfl
  have hBridge3 : q11EdgeS000G031082P08LogY = N3.frac (-364558976519) (1834464279033) := rfl
  have hInt4 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364558976519 : Int) * (-364558976519 : Int) * (3365259191048064483415089 : Int) = (132903247360580793357361 : Int) * 1834464279033 * 1834464279033 := rfl
  have hBridge8 : (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) = N3.frac (132903247360580793357361) (3365259191048064483415089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P08LogY ^ 2) = (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) := pow_two q11EdgeS000G031082P08LogY
  have hBridge10 : (q11EdgeS000G031082P08LogY ^ 2) = N3.frac (132903247360580793357361) (3365259191048064483415089) := hBridge9.trans hBridge8
  have hInt11 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11324969422933473370148900845231957365540272877921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132903247360580793357361 : Int) * (132903247360580793357361 : Int) * (11324969422933473370148900845231957365540272877921 : Int) = (17663273158987725616077125040557874662252884321 : Int) * 3365259191048064483415089 * 3365259191048064483415089 := rfl
  have hBridge15 : (q11EdgeS000G031082P08LogP1 * (q11EdgeS000G031082P08LogY ^ 2)) = N3.frac (17663273158987725616077125040557874662252884321) (11324969422933473370148900845231957365540272877921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11324969422933473370148900845231957365540272877921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11324969422933473370148900845231957365540272877921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17663273158987725616077125040557874662252884321 : Int) * 11324969422933473370148900845231957365540272877921 = (17663273158987725616077125040557874662252884321 : Int) * 11324969422933473370148900845231957365540272877921 := rfl
  have hBridge19 : (q11EdgeS000G031082P08LogP1 * (q11EdgeS000G031082P08LogY ^ 2)) = q11EdgeS000G031082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P08LogY ^ 2) 1 q11EdgeS000G031082P08LogP1 q11EdgeS000G031082P08LogP2 q11EdgeS000G031082P08LogP1_exact hBridge19
theorem q11EdgeS000G031082P08LogP3_exact : (q11EdgeS000G031082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G031082P08LogP3 := by
  have hBridge1 : q11EdgeS000G031082P08LogP3 = N3.frac (2347506361846453016477299459595664144203889751104845129180799546836881) (38111457438865166245452309581691020131190624131870889404371941308466349969) := rfl
  have hBridge2 : q11EdgeS000G031082P08LogP2 = N3.frac (17663273158987725616077125040557874662252884321) (11324969422933473370148900845231957365540272877921) := rfl
  have hBridge3 : q11EdgeS000G031082P08LogY = N3.frac (-364558976519) (1834464279033) := rfl
  have hInt4 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364558976519 : Int) * (-364558976519 : Int) * (3365259191048064483415089 : Int) = (132903247360580793357361 : Int) * 1834464279033 * 1834464279033 := rfl
  have hBridge8 : (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) = N3.frac (132903247360580793357361) (3365259191048064483415089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P08LogY ^ 2) = (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) := pow_two q11EdgeS000G031082P08LogY
  have hBridge10 : (q11EdgeS000G031082P08LogY ^ 2) = N3.frac (132903247360580793357361) (3365259191048064483415089) := hBridge9.trans hBridge8
  have hInt11 : (11324969422933473370148900845231957365540272877921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38111457438865166245452309581691020131190624131870889404371941308466349969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17663273158987725616077125040557874662252884321 : Int) * (132903247360580793357361 : Int) * (38111457438865166245452309581691020131190624131870889404371941308466349969 : Int) = (2347506361846453016477299459595664144203889751104845129180799546836881 : Int) * 11324969422933473370148900845231957365540272877921 * 3365259191048064483415089 := rfl
  have hBridge15 : (q11EdgeS000G031082P08LogP2 * (q11EdgeS000G031082P08LogY ^ 2)) = N3.frac (2347506361846453016477299459595664144203889751104845129180799546836881) (38111457438865166245452309581691020131190624131870889404371941308466349969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38111457438865166245452309581691020131190624131870889404371941308466349969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38111457438865166245452309581691020131190624131870889404371941308466349969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2347506361846453016477299459595664144203889751104845129180799546836881 : Int) * 38111457438865166245452309581691020131190624131870889404371941308466349969 = (2347506361846453016477299459595664144203889751104845129180799546836881 : Int) * 38111457438865166245452309581691020131190624131870889404371941308466349969 := rfl
  have hBridge19 : (q11EdgeS000G031082P08LogP2 * (q11EdgeS000G031082P08LogY ^ 2)) = q11EdgeS000G031082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P08LogY ^ 2) 2 q11EdgeS000G031082P08LogP2 q11EdgeS000G031082P08LogP3 q11EdgeS000G031082P08LogP2_exact hBridge19
theorem q11EdgeS000G031082P08LogP4_exact : (q11EdgeS000G031082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G031082P08LogP4 := by
  have hBridge1 : q11EdgeS000G031082P08LogP4 = N3.frac (311991218689016227688823793866046073946993426611126809475066637997528765434269899483807631041) (128254932430378128831246551851100890171513752513107719971988674173074421258068938458947039769282241) := rfl
  have hBridge2 : q11EdgeS000G031082P08LogP3 = N3.frac (2347506361846453016477299459595664144203889751104845129180799546836881) (38111457438865166245452309581691020131190624131870889404371941308466349969) := rfl
  have hBridge3 : q11EdgeS000G031082P08LogY = N3.frac (-364558976519) (1834464279033) := rfl
  have hInt4 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364558976519 : Int) * (-364558976519 : Int) * (3365259191048064483415089 : Int) = (132903247360580793357361 : Int) * 1834464279033 * 1834464279033 := rfl
  have hBridge8 : (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) = N3.frac (132903247360580793357361) (3365259191048064483415089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P08LogY ^ 2) = (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) := pow_two q11EdgeS000G031082P08LogY
  have hBridge10 : (q11EdgeS000G031082P08LogY ^ 2) = N3.frac (132903247360580793357361) (3365259191048064483415089) := hBridge9.trans hBridge8
  have hInt11 : (38111457438865166245452309581691020131190624131870889404371941308466349969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128254932430378128831246551851100890171513752513107719971988674173074421258068938458947039769282241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2347506361846453016477299459595664144203889751104845129180799546836881 : Int) * (132903247360580793357361 : Int) * (128254932430378128831246551851100890171513752513107719971988674173074421258068938458947039769282241 : Int) = (311991218689016227688823793866046073946993426611126809475066637997528765434269899483807631041 : Int) * 38111457438865166245452309581691020131190624131870889404371941308466349969 * 3365259191048064483415089 := rfl
  have hBridge15 : (q11EdgeS000G031082P08LogP3 * (q11EdgeS000G031082P08LogY ^ 2)) = N3.frac (311991218689016227688823793866046073946993426611126809475066637997528765434269899483807631041) (128254932430378128831246551851100890171513752513107719971988674173074421258068938458947039769282241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128254932430378128831246551851100890171513752513107719971988674173074421258068938458947039769282241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128254932430378128831246551851100890171513752513107719971988674173074421258068938458947039769282241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (311991218689016227688823793866046073946993426611126809475066637997528765434269899483807631041 : Int) * 128254932430378128831246551851100890171513752513107719971988674173074421258068938458947039769282241 = (311991218689016227688823793866046073946993426611126809475066637997528765434269899483807631041 : Int) * 128254932430378128831246551851100890171513752513107719971988674173074421258068938458947039769282241 := rfl
  have hBridge19 : (q11EdgeS000G031082P08LogP3 * (q11EdgeS000G031082P08LogY ^ 2)) = q11EdgeS000G031082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P08LogY ^ 2) 3 q11EdgeS000G031082P08LogP3 q11EdgeS000G031082P08LogP4 q11EdgeS000G031082P08LogP3_exact hBridge19
theorem q11EdgeS000G031082P08LogP5_exact : (q11EdgeS000G031082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G031082P08LogP5 := by
  have hBridge1 : q11EdgeS000G031082P08LogP5 = N3.frac (41464646111755381050951373487486375251750721202382580072985647242503480719927977817796564964984661936648174349442801) (431611090158578472727437816508349820996657379255890309851125093609518801347159359412705483316798264785203888985537999134449) := rfl
  have hBridge2 : q11EdgeS000G031082P08LogP4 = N3.frac (311991218689016227688823793866046073946993426611126809475066637997528765434269899483807631041) (128254932430378128831246551851100890171513752513107719971988674173074421258068938458947039769282241) := rfl
  have hBridge3 : q11EdgeS000G031082P08LogY = N3.frac (-364558976519) (1834464279033) := rfl
  have hInt4 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364558976519 : Int) * (-364558976519 : Int) * (3365259191048064483415089 : Int) = (132903247360580793357361 : Int) * 1834464279033 * 1834464279033 := rfl
  have hBridge8 : (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) = N3.frac (132903247360580793357361) (3365259191048064483415089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P08LogY ^ 2) = (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) := pow_two q11EdgeS000G031082P08LogY
  have hBridge10 : (q11EdgeS000G031082P08LogY ^ 2) = N3.frac (132903247360580793357361) (3365259191048064483415089) := hBridge9.trans hBridge8
  have hInt11 : (128254932430378128831246551851100890171513752513107719971988674173074421258068938458947039769282241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (431611090158578472727437816508349820996657379255890309851125093609518801347159359412705483316798264785203888985537999134449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (311991218689016227688823793866046073946993426611126809475066637997528765434269899483807631041 : Int) * (132903247360580793357361 : Int) * (431611090158578472727437816508349820996657379255890309851125093609518801347159359412705483316798264785203888985537999134449 : Int) = (41464646111755381050951373487486375251750721202382580072985647242503480719927977817796564964984661936648174349442801 : Int) * 128254932430378128831246551851100890171513752513107719971988674173074421258068938458947039769282241 * 3365259191048064483415089 := rfl
  have hBridge15 : (q11EdgeS000G031082P08LogP4 * (q11EdgeS000G031082P08LogY ^ 2)) = N3.frac (41464646111755381050951373487486375251750721202382580072985647242503480719927977817796564964984661936648174349442801) (431611090158578472727437816508349820996657379255890309851125093609518801347159359412705483316798264785203888985537999134449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (431611090158578472727437816508349820996657379255890309851125093609518801347159359412705483316798264785203888985537999134449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (431611090158578472727437816508349820996657379255890309851125093609518801347159359412705483316798264785203888985537999134449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41464646111755381050951373487486375251750721202382580072985647242503480719927977817796564964984661936648174349442801 : Int) * 431611090158578472727437816508349820996657379255890309851125093609518801347159359412705483316798264785203888985537999134449 = (41464646111755381050951373487486375251750721202382580072985647242503480719927977817796564964984661936648174349442801 : Int) * 431611090158578472727437816508349820996657379255890309851125093609518801347159359412705483316798264785203888985537999134449 := rfl
  have hBridge19 : (q11EdgeS000G031082P08LogP4 * (q11EdgeS000G031082P08LogY ^ 2)) = q11EdgeS000G031082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P08LogY ^ 2) 4 q11EdgeS000G031082P08LogP4 q11EdgeS000G031082P08LogP5 q11EdgeS000G031082P08LogP4_exact hBridge19
theorem q11EdgeS000G031082P08LogP6_exact : (q11EdgeS000G031082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G031082P08LogP6 := by
  have hBridge1 : q11EdgeS000G031082P08LogP6 = N3.frac (5510786118909570002652679296108887523524159828221857263755203194633112754262718125609265387274579865273635554068459136941719526412421808161) (1452483188114431016925448427995103841583288160964838906624087370305820898739293005052091957769126429287406568394209823572059317451128721197586300961) := rfl
  have hBridge2 : q11EdgeS000G031082P08LogP5 = N3.frac (41464646111755381050951373487486375251750721202382580072985647242503480719927977817796564964984661936648174349442801) (431611090158578472727437816508349820996657379255890309851125093609518801347159359412705483316798264785203888985537999134449) := rfl
  have hBridge3 : q11EdgeS000G031082P08LogY = N3.frac (-364558976519) (1834464279033) := rfl
  have hInt4 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364558976519 : Int) * (-364558976519 : Int) * (3365259191048064483415089 : Int) = (132903247360580793357361 : Int) * 1834464279033 * 1834464279033 := rfl
  have hBridge8 : (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) = N3.frac (132903247360580793357361) (3365259191048064483415089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P08LogY ^ 2) = (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) := pow_two q11EdgeS000G031082P08LogY
  have hBridge10 : (q11EdgeS000G031082P08LogY ^ 2) = N3.frac (132903247360580793357361) (3365259191048064483415089) := hBridge9.trans hBridge8
  have hInt11 : (431611090158578472727437816508349820996657379255890309851125093609518801347159359412705483316798264785203888985537999134449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1452483188114431016925448427995103841583288160964838906624087370305820898739293005052091957769126429287406568394209823572059317451128721197586300961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41464646111755381050951373487486375251750721202382580072985647242503480719927977817796564964984661936648174349442801 : Int) * (132903247360580793357361 : Int) * (1452483188114431016925448427995103841583288160964838906624087370305820898739293005052091957769126429287406568394209823572059317451128721197586300961 : Int) = (5510786118909570002652679296108887523524159828221857263755203194633112754262718125609265387274579865273635554068459136941719526412421808161 : Int) * 431611090158578472727437816508349820996657379255890309851125093609518801347159359412705483316798264785203888985537999134449 * 3365259191048064483415089 := rfl
  have hBridge15 : (q11EdgeS000G031082P08LogP5 * (q11EdgeS000G031082P08LogY ^ 2)) = N3.frac (5510786118909570002652679296108887523524159828221857263755203194633112754262718125609265387274579865273635554068459136941719526412421808161) (1452483188114431016925448427995103841583288160964838906624087370305820898739293005052091957769126429287406568394209823572059317451128721197586300961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1452483188114431016925448427995103841583288160964838906624087370305820898739293005052091957769126429287406568394209823572059317451128721197586300961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1452483188114431016925448427995103841583288160964838906624087370305820898739293005052091957769126429287406568394209823572059317451128721197586300961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5510786118909570002652679296108887523524159828221857263755203194633112754262718125609265387274579865273635554068459136941719526412421808161 : Int) * 1452483188114431016925448427995103841583288160964838906624087370305820898739293005052091957769126429287406568394209823572059317451128721197586300961 = (5510786118909570002652679296108887523524159828221857263755203194633112754262718125609265387274579865273635554068459136941719526412421808161 : Int) * 1452483188114431016925448427995103841583288160964838906624087370305820898739293005052091957769126429287406568394209823572059317451128721197586300961 := rfl
  have hBridge19 : (q11EdgeS000G031082P08LogP5 * (q11EdgeS000G031082P08LogY ^ 2)) = q11EdgeS000G031082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P08LogY ^ 2) 5 q11EdgeS000G031082P08LogP5 q11EdgeS000G031082P08LogP6 q11EdgeS000G031082P08LogP5_exact hBridge19
def q11EdgeS000G031082P08LogPositive : QI := ⟨((159611633895 : Rat) / 549755813888), ((319223271245 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G031082P08LogPositive_exact : logPos q11EdgeS000G031082P08LogArgument q11EdgeS000G031082P08LogK = q11EdgeS000G031082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G031082P08LogArgument q11EdgeS000G031082P08LogK q11EdgeS000G031082P08LogDown q11EdgeS000G031082P08LogUp q11EdgeS000G031082P08LogY q11EdgeS000G031082P08LogH0 q11EdgeS000G031082P08LogP6 q11EdgeS000G031082P08LogPositive
    q11EdgeS000G031082P08LogDown_exact q11EdgeS000G031082P08LogUp_exact q11EdgeS000G031082P08LogY_exact q11EdgeS000G031082P08LogH0_exact q11EdgeS000G031082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P08LogDown = N3.frac (734952651257) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G031082P08LogUp = N3.frac (367476325629) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G031082P08LogY = N3.frac (-364558976519) (1834464279033) := rfl
  have hBridge7 : q11EdgeS000G031082P08LogH0 = N3.frac (168411118052147628444039732311828368134208283479550027851913418581645023778419286238761449518422723457137790446500320199570508) (166170269711052712000063559355714681083713091013517769292683161039664738518656353373891611076967331942303497259432129666762865) := rfl
  have hBridge8 : q11EdgeS000G031082P08LogP6 = N3.frac (5510786118909570002652679296108887523524159828221857263755203194633112754262718125609265387274579865273635554068459136941719526412421808161) (1452483188114431016925448427995103841583288160964838906624087370305820898739293005052091957769126429287406568394209823572059317451128721197586300961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (734952651257 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734952651256 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G031082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834464279033 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834464279032 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364558976519 : Int) * 1 < (0 : Int) * 1834464279033 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364558976518 rfl
  have hBridge16 : q11EdgeS000G031082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G031082P08LogY) = N3.frac (364558976519) (1834464279033) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364558976519) (1834464279033))
  have hInt18 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (166170269711052712000063559355714681083713091013517769292683161039664738518656353373891611076967331942303497259432129666762865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (304833424022205470550655984863656934422687258624736785902636441378728009262659391711920951399795713263631376653298653108133909685202509545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364558976519 : Int) * (168411118052147628444039732311828368134208283479550027851913418581645023778419286238761449518422723457137790446500320199570508 : Int) * (304833424022205470550655984863656934422687258624736785902636441378728009262659391711920951399795713263631376653298653108133909685202509545 : Int) = (-61395784831511424295452217277370883644596925457676574220351499973926946508029953230853375102629073498726726250333252757361206219856901652 : Int) * 1834464279033 * 166170269711052712000063559355714681083713091013517769292683161039664738518656353373891611076967331942303497259432129666762865 := rfl
  have hBridge22 : (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogH0) = N3.frac (-61395784831511424295452217277370883644596925457676574220351499973926946508029953230853375102629073498726726250333252757361206219856901652) (304833424022205470550655984863656934422687258624736785902636441378728009262659391711920951399795713263631376653298653108133909685202509545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (304833424022205470550655984863656934422687258624736785902636441378728009262659391711920951399795713263631376653298653108133909685202509545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (304833424022205470550655984863656934422687258624736785902636441378728009262659391711920951399795713263631376653298653108133909685202509545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-61395784831511424295452217277370883644596925457676574220351499973926946508029953230853375102629073498726726250333252757361206219856901652 : Int) * (304833424022205470550655984863656934422687258624736785902636441378728009262659391711920951399795713263631376653298653108133909685202509545 : Int) = (-122791569663022848590904434554741767289193850915353148440702999947853893016059906461706750205258146997453452500666505514722412439713803304 : Int) * 1 * 304833424022205470550655984863656934422687258624736785902636441378728009262659391711920951399795713263631376653298653108133909685202509545 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogH0)) = N3.frac (-122791569663022848590904434554741767289193850915353148440702999947853893016059906461706750205258146997453452500666505514722412439713803304) (304833424022205470550655984863656934422687258624736785902636441378728009262659391711920951399795713263631376653298653108133909685202509545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1452483188114431016925448427995103841583288160964838906624087370305820898739293005052091957769126429287406568394209823572059317451128721197586300961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2664528524491893010167155770772261382404055361425847658503144445719668627729001241141025899917357998168947946435632728530843924511094924743809417932218220050713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364558976519 : Int) * (5510786118909570002652679296108887523524159828221857263755203194633112754262718125609265387274579865273635554068459136941719526412421808161 : Int) * (2664528524491893010167155770772261382404055361425847658503144445719668627729001241141025899917357998168947946435632728530843924511094924743809417932218220050713 : Int) = (2009006547324785072481444879222597374755656242945935135739902711196326739401141674311103872888273002509881487465406949422847334300869882271289521571559 : Int) * 1834464279033 * 1452483188114431016925448427995103841583288160964838906624087370305820898739293005052091957769126429287406568394209823572059317451128721197586300961 := rfl
  have hBridge32 : ((-q11EdgeS000G031082P08LogY) * q11EdgeS000G031082P08LogP6) = N3.frac (2009006547324785072481444879222597374755656242945935135739902711196326739401141674311103872888273002509881487465406949422847334300869882271289521571559) (2664528524491893010167155770772261382404055361425847658503144445719668627729001241141025899917357998168947946435632728530843924511094924743809417932218220050713) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834464279033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364558976519 : Int) * (-364558976519 : Int) * (3365259191048064483415089 : Int) = (132903247360580793357361 : Int) * 1834464279033 * 1834464279033 := rfl
  have hBridge37 : (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) = N3.frac (132903247360580793357361) (3365259191048064483415089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G031082P08LogY ^ 2) = (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogY) := pow_two q11EdgeS000G031082P08LogY
  have hBridge39 : (q11EdgeS000G031082P08LogY ^ 2) = N3.frac (132903247360580793357361) (3365259191048064483415089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3365259191048064483415089 - (132903247360580793357361 : Int) * 1) * (3365259191048064483415089 : Int) = (3232355943687483690057728 : Int) * 1 * 3365259191048064483415089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G031082P08LogY ^ 2)) = N3.frac (3232355943687483690057728) (3365259191048064483415089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2664528524491893010167155770772261382404055361425847658503144445719668627729001241141025899917357998168947946435632728530843924511094924743809417932218220050713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3365259191048064483415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2559299038890344997146083734952895383098529141068187533789030601495781509467065321005067791037209030584443638882161040219856066059846973447872960863803094859776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3232355943687483690057728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2009006547324785072481444879222597374755656242945935135739902711196326739401141674311103872888273002509881487465406949422847334300869882271289521571559 : Int) * 3365259191048064483415089 * (2559299038890344997146083734952895383098529141068187533789030601495781509467065321005067791037209030584443638882161040219856066059846973447872960863803094859776 : Int) = (2009006547324785072481444879222597374755656242945935135739902711196326739401141674311103872888273002509881487465406949422847334300869882271289521571559 : Int) * 2664528524491893010167155770772261382404055361425847658503144445719668627729001241141025899917357998168947946435632728530843924511094924743809417932218220050713 * (3232355943687483690057728 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G031082P08LogY) * q11EdgeS000G031082P08LogP6) / ((1 : Rat) - (q11EdgeS000G031082P08LogY ^ 2))) = N3.frac (2009006547324785072481444879222597374755656242945935135739902711196326739401141674311103872888273002509881487465406949422847334300869882271289521571559) (2559299038890344997146083734952895383098529141068187533789030601495781509467065321005067791037209030584443638882161040219856066059846973447872960863803094859776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2559299038890344997146083734952895383098529141068187533789030601495781509467065321005067791037209030584443638882161040219856066059846973447872960863803094859776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1279649519445172498573041867476447691549264570534093766894515300747890754733532660502533895518604515292221819441080520109928033029923486723936480431901547429888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2009006547324785072481444879222597374755656242945935135739902711196326739401141674311103872888273002509881487465406949422847334300869882271289521571559 : Int) * (1279649519445172498573041867476447691549264570534093766894515300747890754733532660502533895518604515292221819441080520109928033029923486723936480431901547429888 : Int) = (2009006547324785072481444879222597374755656242945935135739902711196326739401141674311103872888273002509881487465406949422847334300869882271289521571559 : Int) * 1 * 2559299038890344997146083734952895383098529141068187533789030601495781509467065321005067791037209030584443638882161040219856066059846973447872960863803094859776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G031082P08LogY) * q11EdgeS000G031082P08LogP6) / ((1 : Rat) - (q11EdgeS000G031082P08LogY ^ 2)))) = N3.frac (2009006547324785072481444879222597374755656242945935135739902711196326739401141674311103872888273002509881487465406949422847334300869882271289521571559) (1279649519445172498573041867476447691549264570534093766894515300747890754733532660502533895518604515292221819441080520109928033029923486723936480431901547429888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G031082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G031082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G031082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G031082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((367476325629 : Int) * 1099511627776 - (734952651257 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G031082P08LogUp - q11EdgeS000G031082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734952651257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (734952651257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (734952651257 : Int) = (1 : Int) * 1099511627776 * (734952651257 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G031082P08LogUp - q11EdgeS000G031082P08LogDown) / q11EdgeS000G031082P08LogDown) = N3.frac (1) (734952651257) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (304833424022205470550655984863656934422687258624736785902636441378728009262659391711920951399795713263631376653298653108133909685202509545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1279649519445172498573041867476447691549264570534093766894515300747890754733532660502533895518604515292221819441080520109928033029923486723936480431901547429888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (44787733180581037450056465361675669204224259968693281841308035526176176415673643117588686343151158035227763680437818203847481156047322035337776815116554160046080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-122791569663022848590904434554741767289193850915353148440702999947853893016059906461706750205258146997453452500666505514722412439713803304 : Int) * 1279649519445172498573041867476447691549264570534093766894515300747890754733532660502533895518604515292221819441080520109928033029923486723936480431901547429888 - (2009006547324785072481444879222597374755656242945935135739902711196326739401141674311103872888273002509881487465406949422847334300869882271289521571559 : Int) * 304833424022205470550655984863656934422687258624736785902636441378728009262659391711920951399795713263631376653298653108133909685202509545) * (44787733180581037450056465361675669204224259968693281841308035526176176415673643117588686343151158035227763680437818203847481156047322035337776815116554160046080 : Int) = (-18041184617360120674890870310267269610793719573555702948595682830357866361760196689406218566368760455890773662055781743099342930773803554572613112980947354874261 : Int) * 304833424022205470550655984863656934422687258624736785902636441378728009262659391711920951399795713263631376653298653108133909685202509545 * 1279649519445172498573041867476447691549264570534093766894515300747890754733532660502533895518604515292221819441080520109928033029923486723936480431901547429888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P08LogY) * q11EdgeS000G031082P08LogP6) / ((1 : Rat) - (q11EdgeS000G031082P08LogY ^ 2))))) = N3.frac (-18041184617360120674890870310267269610793719573555702948595682830357866361760196689406218566368760455890773662055781743099342930773803554572613112980947354874261) (44787733180581037450056465361675669204224259968693281841308035526176176415673643117588686343151158035227763680437818203847481156047322035337776815116554160046080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G031082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (44787733180581037450056465361675669204224259968693281841308035526176176415673643117588686343151158035227763680437818203847481156047322035337776815116554160046080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4271291082437614197736403022925917549536157605046585258608630707376115457122196494826191553416362575075889938396245785126445880512935832532670670997291008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-18041184617360120674890870310267269610793719573555702948595682830357866361760196689406218566368760455890773662055781743099342930773803554572613112980947354874261 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 44787733180581037450056465361675669204224259968693281841308035526176176415673643117588686343151158035227763680437818203847481156047322035337776815116554160046080) * (4271291082437614197736403022925917549536157605046585258608630707376115457122196494826191553416362575075889938396245785126445880512935832532670670997291008000000000000000000000 : Int) = (1240091930430482607743897061039031291369628497838099008205413431143892474046673235302461993814545301372149354513510611568633328135043208749067481199066846783473562633537369211 : Int) * 44787733180581037450056465361675669204224259968693281841308035526176176415673643117588686343151158035227763680437818203847481156047322035337776815116554160046080 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P08LogY) * q11EdgeS000G031082P08LogP6) / ((1 : Rat) - (q11EdgeS000G031082P08LogY ^ 2))))) + ((q11EdgeS000G031082P08LogK : Rat) * L2.lo)) = N3.frac (1240091930430482607743897061039031291369628497838099008205413431143892474046673235302461993814545301372149354513510611568633328135043208749067481199066846783473562633537369211) (4271291082437614197736403022925917549536157605046585258608630707376115457122196494826191553416362575075889938396245785126445880512935832532670670997291008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (304833424022205470550655984863656934422687258624736785902636441378728009262659391711920951399795713263631376653298653108133909685202509545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1279649519445172498573041867476447691549264570534093766894515300747890754733532660502533895518604515292221819441080520109928033029923486723936480431901547429888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14929244393527012483352155120558556401408086656231093947102678508725392138557881039196228781050386011742587893479272734615827052015774011779258938372184720015360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-122791569663022848590904434554741767289193850915353148440702999947853893016059906461706750205258146997453452500666505514722412439713803304 : Int) * 1279649519445172498573041867476447691549264570534093766894515300747890754733532660502533895518604515292221819441080520109928033029923486723936480431901547429888 + (2009006547324785072481444879222597374755656242945935135739902711196326739401141674311103872888273002509881487465406949422847334300869882271289521571559 : Int) * 304833424022205470550655984863656934422687258624736785902636441378728009262659391711920951399795713263631376653298653108133909685202509545) * (14929244393527012483352155120558556401408086656231093947102678508725392138557881039196228781050386011742587893479272734615827052015774011779258938372184720015360 : Int) = (-6013728158909887454051971745522042688403967780219921980793407776188225526005774977108767121530496451237221162121359206840285490391496717837240451330226948288377 : Int) * 304833424022205470550655984863656934422687258624736785902636441378728009262659391711920951399795713263631376653298653108133909685202509545 * 1279649519445172498573041867476447691549264570534093766894515300747890754733532660502533895518604515292221819441080520109928033029923486723936480431901547429888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P08LogY) * q11EdgeS000G031082P08LogP6) / ((1 : Rat) - (q11EdgeS000G031082P08LogY ^ 2))))) = N3.frac (-6013728158909887454051971745522042688403967780219921980793407776188225526005774977108767121530496451237221162121359206840285490391496717837240451330226948288377) (14929244393527012483352155120558556401408086656231093947102678508725392138557881039196228781050386011742587893479272734615827052015774011779258938372184720015360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14929244393527012483352155120558556401408086656231093947102678508725392138557881039196228781050386011742587893479272734615827052015774011779258938372184720015360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734952651257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14929244393527012483352155120558556401408086656231093947102678508725392138557881039196228781050386011742587893479272734615827052015774011779258938372184720015360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6013728158909887454051971745522042688403967780219921980793407776188225526005774977108767121530496451237221162121359206840285490391496717837240451330226948288377 : Int) * 734952651257 + (1 : Int) * 14929244393527012483352155120558556401408086656231093947102678508725392138557881039196228781050386011742587893479272734615827052015774011779258938372184720015360) * (14929244393527012483352155120558556401408086656231093947102678508725392138557881039196228781050386011742587893479272734615827052015774011779258938372184720015360 : Int) = (-6013728158889574248340021032910243670647480758802278407790095082939294968241516720432115567996203832537983103306549371181806934920054737426103482662952819371897 : Int) * 14929244393527012483352155120558556401408086656231093947102678508725392138557881039196228781050386011742587893479272734615827052015774011779258938372184720015360 * 734952651257 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P08LogY) * q11EdgeS000G031082P08LogP6) / ((1 : Rat) - (q11EdgeS000G031082P08LogY ^ 2))))) + ((q11EdgeS000G031082P08LogUp - q11EdgeS000G031082P08LogDown) / q11EdgeS000G031082P08LogDown)) = N3.frac (-6013728158889574248340021032910243670647480758802278407790095082939294968241516720432115567996203832537983103306549371181806934920054737426103482662952819371897) (14929244393527012483352155120558556401408086656231093947102678508725392138557881039196228781050386011742587893479272734615827052015774011779258938372184720015360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G031082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14929244393527012483352155120558556401408086656231093947102678508725392138557881039196228781050386011742587893479272734615827052015774011779258938372184720015360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1423763694145871399245467674308639183178719201682195086202876902458705152374065498275397184472120858358629979465415261708815293504311944177556890332430336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6013728158889574248340021032910243670647480758802278407790095082939294968241516720432115567996203832537983103306549371181806934920054737426103482662952819371897 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 14929244393527012483352155120558556401408086656231093947102678508725392138557881039196228781050386011742587893479272734615827052015774011779258938372184720015360) * (1423763694145871399245467674308639183178719201682195086202876902458705152374065498275397184472120858358629979465415261708815293504311944177556890332430336000000000000000000000 : Int) = (413363981282619960749697398868489341420915269215945194584834346175513480108152990577735643865478170417481799254826667084727684546133290515606307277872193594684076974721188823 : Int) * 14929244393527012483352155120558556401408086656231093947102678508725392138557881039196228781050386011742587893479272734615827052015774011779258938372184720015360 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P08LogY) * q11EdgeS000G031082P08LogP6) / ((1 : Rat) - (q11EdgeS000G031082P08LogY ^ 2))))) + ((q11EdgeS000G031082P08LogUp - q11EdgeS000G031082P08LogDown) / q11EdgeS000G031082P08LogDown)) + ((q11EdgeS000G031082P08LogK : Rat) * L2.hi)) = N3.frac (413363981282619960749697398868489341420915269215945194584834346175513480108152990577735643865478170417481799254826667084727684546133290515606307277872193594684076974721188823) (1423763694145871399245467674308639183178719201682195086202876902458705152374065498275397184472120858358629979465415261708815293504311944177556890332430336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4271291082437614197736403022925917549536157605046585258608630707376115457122196494826191553416362575075889938396245785126445880512935832532670670997291008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319223267790 : Int) * 4271291082437614197736403022925917549536157605046585258608630707376115457122196494826191553416362575075889938396245785126445880512935832532670670997291008000000000000000000000 ≤ (1240091930430482607743897061039031291369628497838099008205413431143892474046673235302461993814545301372149354513510611568633328135043208749067481199066846783473562633537369211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1480597437035766493962037796978140702934795987495979146131675000896328324081558757337548105799629755706373713999055035522438972118027443607051187789574346662562190111314804736 rfl
  have hInt115 : (1240091930430482607743897061039031291369628497838099008205413431143892474046673235302461993814545301372149354513510611568633328135043208749067481199066846783473562633537369211 : Int) * 1099511627776 < ((319223267790 : Int)+1) * 4271291082437614197736403022925917549536157605046585258608630707376115457122196494826191553416362575075889938396245785126445880512935832532670670997291008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2790693645401847703774365225947776846601361617550606112476955706479787133040637737488643447616732819369516224397190749604006908394908388925619483207716661337437809888685195263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P08LogY) * q11EdgeS000G031082P08LogP6) / ((1 : Rat) - (q11EdgeS000G031082P08LogY ^ 2))))) + ((q11EdgeS000G031082P08LogK : Rat) * L2.lo))) = N3.frac (319223267790) 1099511627776 := root129_rdn_cert (319223267790 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1423763694145871399245467674308639183178719201682195086202876902458705152374065498275397184472120858358629979465415261708815293504311944177556890332430336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319223271245 : Int)-1) * 1423763694145871399245467674308639183178719201682195086202876902458705152374065498275397184472120858358629979465415261708815293504311944177556890332430336000000000000000000000 < (413363981282619960749697398868489341420915269215945194584834346175513480108152990577735643865478170417481799254826667084727684546133290515606307277872193594684076974721188823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 334508757811271995865280195429886580290661064111337040033741341019230091979378820169590204552700022409326345491385560788010981696163546835120646316832270943775926534587547647 rfl
  have hInt119 : (413363981282619960749697398868489341420915269215945194584834346175513480108152990577735643865478170417481799254826667084727684546133290515606307277872193594684076974721188823 : Int) * 1099511627776 ≤ (319223271245 : Int) * 1423763694145871399245467674308639183178719201682195086202876902458705152374065498275397184472120858358629979465415261708815293504311944177556890332430336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1089254936334599403380187478878752602888058137570858046169135561439475060394686678105806979919420835949303633974029700920804311808148397342436244015598065056224073465412452352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P08LogY) * q11EdgeS000G031082P08LogP6) / ((1 : Rat) - (q11EdgeS000G031082P08LogY ^ 2))))) + ((q11EdgeS000G031082P08LogUp - q11EdgeS000G031082P08LogDown) / q11EdgeS000G031082P08LogDown)) + ((q11EdgeS000G031082P08LogK : Rat) * L2.hi))) = N3.frac (319223271245) 1099511627776 := root129_rup_cert (319223271245 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G031082P08LogPositive.lo = N3.frac (159611633895) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G031082P08LogPositive.hi = N3.frac (319223271245) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319223267790 : Int) * 549755813888 = (159611633895 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P08LogY) * q11EdgeS000G031082P08LogP6) / ((1 : Rat) - (q11EdgeS000G031082P08LogY ^ 2))))) + ((q11EdgeS000G031082P08LogK : Rat) * L2.lo))) = q11EdgeS000G031082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319223271245 : Int) * 1099511627776 = (319223271245 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G031082P08LogY * q11EdgeS000G031082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P08LogY) * q11EdgeS000G031082P08LogP6) / ((1 : Rat) - (q11EdgeS000G031082P08LogY ^ 2))))) + ((q11EdgeS000G031082P08LogUp - q11EdgeS000G031082P08LogDown) / q11EdgeS000G031082P08LogDown)) + ((q11EdgeS000G031082P08LogK : Rat) * L2.hi))) = q11EdgeS000G031082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G031082P08LogValue : QI := ⟨((159611633895 : Rat) / 549755813888), ((319223271245 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G031082P08LogValue_exact : logI q11EdgeS000G031082P08LogArgument = q11EdgeS000G031082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G031082P08LogArgument q11EdgeS000G031082P08LogK q11EdgeS000G031082P08LogPositive q11EdgeS000G031082P08LogValue q11EdgeS000G031082P08LogK_exact q11EdgeS000G031082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P08LogArgument = N3.frac (33460821296785404955842099920095215814014401) (25029205641900528618149519113985010025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25029205641900528618149519113985010025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25029205641900528618149519113985010024999999 rfl
  have hInt7 : (0 : Int) * 25029205641900528618149519113985010025000000 < (33460821296785404955842099920095215814014401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33460821296785404955842099920095215814014400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G031082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082P08LogPositive.lo = N3.frac (159611633895) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G031082P08LogPositive.hi = N3.frac (319223271245) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G031082P08LogValue.lo = N3.frac (159611633895) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G031082P08LogValue.hi = N3.frac (319223271245) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (159611633895 : Int) * 549755813888 = (159611633895 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G031082P08LogPositive.lo = q11EdgeS000G031082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319223271245 : Int) * 1099511627776 = (319223271245 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G031082P08LogPositive.hi = q11EdgeS000G031082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G031082P08AtanMagnitude : Rat := ((5777911819651894912799 : Rat) / 276688093550000000000)
def q11EdgeS000G031082P08AtanReduced : Rat := ((276688093550000000000 : Rat) / 5777911819651894912799)
def q11EdgeS000G031082P08AtanRatio : Rat := ((276688093550000000000 : Rat) / 5777911819651894912799)
def q11EdgeS000G031082P08AtanDown : Rat := ((52652547429 : Rat) / 1099511627776)
def q11EdgeS000G031082P08AtanUp : Rat := ((26326273715 : Rat) / 549755813888)
def q11EdgeS000G031082P08AtanIndex : Nat := 0
theorem q11EdgeS000G031082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G031082P08AtanArgument = q11EdgeS000G031082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G031082P08AtanArgument = N3.frac (5777911819651894912799) (276688093550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (0 : Int) * 276688093550000000000 ≤ (5777911819651894912799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5777911819651894912799 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G031082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G031082P08AtanMagnitude = N3.frac (5777911819651894912799) (276688093550000000000) := rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5777911819651894912799 : Int) * 276688093550000000000 = (5777911819651894912799 : Int) * 276688093550000000000 := rfl
  have hBridge11 : q11EdgeS000G031082P08AtanArgument = q11EdgeS000G031082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G031082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G031082P08AtanMagnitude = q11EdgeS000G031082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G031082P08AtanMagnitude = N3.frac (5777911819651894912799) (276688093550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (1 : Int) * 276688093550000000000 < (5777911819651894912799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501223726101894912798 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G031082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5777911819651894912799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5777911819651894912799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 276688093550000000000 * (5777911819651894912799 : Int) = (276688093550000000000 : Int) * 1 * (5777911819651894912799 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G031082P08AtanMagnitude) = N3.frac (276688093550000000000) (5777911819651894912799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G031082P08AtanReduced = N3.frac (276688093550000000000) (5777911819651894912799) := rfl
  have hInt14 : (5777911819651894912799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5777911819651894912799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (276688093550000000000 : Int) * 5777911819651894912799 = (276688093550000000000 : Int) * 5777911819651894912799 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G031082P08AtanMagnitude) = q11EdgeS000G031082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G031082P08AtanIndex_exact : atIdx q11EdgeS000G031082P08AtanReduced = q11EdgeS000G031082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G031082P08AtanReduced = N3.frac (276688093550000000000) (5777911819651894912799) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5777911819651894912799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5777911819651894912798 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (276688093550000000000 : Int) * 8 < (1 : Int) * 5777911819651894912799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3564407071251894912798 rfl
  have hBridge13 : q11EdgeS000G031082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G031082P08AtanIndex]
theorem q11EdgeS000G031082P08AtanRatio_exact : (q11EdgeS000G031082P08AtanReduced - (q11EdgeS000G031082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G031082P08AtanReduced * ((q11EdgeS000G031082P08AtanIndex : Rat) / 4)) = q11EdgeS000G031082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G031082P08AtanReduced = N3.frac (276688093550000000000) (5777911819651894912799) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G031082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G031082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G031082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G031082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5777911819651894912799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5777911819651894912799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((276688093550000000000 : Int) * 1 - (0 : Int) * 5777911819651894912799) * (5777911819651894912799 : Int) = (276688093550000000000 : Int) * 5777911819651894912799 * 1 := rfl
  have hBridge16 : (q11EdgeS000G031082P08AtanReduced - ((q11EdgeS000G031082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (276688093550000000000) (5777911819651894912799) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5777911819651894912799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (276688093550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5777911819651894912799 * 1 := rfl
  have hBridge22 : (q11EdgeS000G031082P08AtanReduced * ((q11EdgeS000G031082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G031082P08AtanReduced * ((q11EdgeS000G031082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5777911819651894912799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5777911819651894912799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (276688093550000000000 : Int) * 1 * (5777911819651894912799 : Int) = (276688093550000000000 : Int) * 5777911819651894912799 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082P08AtanReduced - ((q11EdgeS000G031082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082P08AtanReduced * ((q11EdgeS000G031082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (276688093550000000000) (5777911819651894912799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G031082P08AtanRatio = N3.frac (276688093550000000000) (5777911819651894912799) := rfl
  have hInt35 : (5777911819651894912799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5777911819651894912799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (276688093550000000000 : Int) * 5777911819651894912799 = (276688093550000000000 : Int) * 5777911819651894912799 := rfl
  have hBridge38 : ((q11EdgeS000G031082P08AtanReduced - ((q11EdgeS000G031082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082P08AtanReduced * ((q11EdgeS000G031082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G031082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G031082P08AtanDown_exact : rdn q11EdgeS000G031082P08AtanRatio = q11EdgeS000G031082P08AtanDown := by
  have hBridge1 : q11EdgeS000G031082P08AtanRatio = N3.frac (276688093550000000000) (5777911819651894912799) := rfl
  have hInt2 : 0 < (5777911819651894912799 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (52652547429 : Int) * 5777911819651894912799 ≤ (276688093550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 597575278926833356229 rfl
  have hInt4 : (276688093550000000000 : Int) * 1099511627776 < ((52652547429 : Int)+1) * 5777911819651894912799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5180336540725061556569 rfl
  have hBridge5 : (rdn q11EdgeS000G031082P08AtanRatio) = N3.frac (52652547429) 1099511627776 := root129_rdn_cert (52652547429 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082P08AtanDown = N3.frac (52652547429) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52652547429 : Int) * 1099511627776 = (52652547429 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G031082P08AtanRatio) = q11EdgeS000G031082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G031082P08AtanUp_exact : rup q11EdgeS000G031082P08AtanRatio = q11EdgeS000G031082P08AtanUp := by
  have hBridge1 : q11EdgeS000G031082P08AtanRatio = N3.frac (276688093550000000000) (5777911819651894912799) := rfl
  have hInt2 : 0 < (5777911819651894912799 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((52652547430 : Int)-1) * 5777911819651894912799 < (276688093550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 597575278926833356228 rfl
  have hInt4 : (276688093550000000000 : Int) * 1099511627776 ≤ (52652547430 : Int) * 5777911819651894912799 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5180336540725061556570 rfl
  have hBridge5 : (rup q11EdgeS000G031082P08AtanRatio) = N3.frac (52652547430) 1099511627776 := root129_rup_cert (52652547430 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082P08AtanUp = N3.frac (26326273715) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52652547430 : Int) * 549755813888 = (26326273715 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G031082P08AtanRatio) = q11EdgeS000G031082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G031082P08AtanH0 : Rat := ((993407311229547992897129058349083762798757688830523852870832230152693704608433185302501874105757083943659214461984331453877 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G031082P08AtanH1 : Rat := ((821225371512266449214274314821710885427468159245911925035993797511790130941442355872370721819734089 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G031082P08AtanH2 : Rat := ((135824776793101647474982170952642012858635803182968604999375539529396073477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G031082P08AtanH3 : Rat := ((16047897917829548645845749552238968705379543733655 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G031082P08AtanH4 : Rat := ((13273233399004053071177567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G031082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082P08AtanP1 : Rat := ((2772290750763094510041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G031082P08AtanP2 : Rat := ((7685596006766602203707206072754713849821681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G031082P08AtanP3 : Rat := ((21306706723660824817423729533122021516667313550153582517913998921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G031082P08AtanP4 : Rat := ((59068385979226741706593481711093893039922414872769141242528856836006726861995497665761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G031082P08AtanP5 : Rat := ((163754740112714749243559027824597585161557780092887172382095555603907599776363031442170379725551849476406201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G031082P08AtanP6 : Rat := ((453975751408093399889691540605532359528597469678895954816832334694832817559120842425468172288443414491146162899480322341589164241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G031082P08AtanH6_exact : hsum (-q11EdgeS000G031082P08AtanDown ^ 2) 6 0 = q11EdgeS000G031082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G031082P08AtanDown = N3.frac (52652547429) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52652547429 : Int) * (52652547429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2772290750763094510041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P08AtanDown ^ 2) = (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) := pow_two q11EdgeS000G031082P08AtanDown
  have hBridge8 : (q11EdgeS000G031082P08AtanDown ^ 2) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P08AtanDown ^ 2)) = N3.frac (-2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G031082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G031082P08AtanH5_exact : hsum (-q11EdgeS000G031082P08AtanDown ^ 2) 5 1 = q11EdgeS000G031082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G031082P08AtanDown = N3.frac (52652547429) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52652547429 : Int) * (52652547429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2772290750763094510041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P08AtanDown ^ 2) = (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) := pow_two q11EdgeS000G031082P08AtanDown
  have hBridge8 : (q11EdgeS000G031082P08AtanDown ^ 2) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P08AtanDown ^ 2)) = N3.frac (-2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2772290750763094510041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P08AtanDown ^ 2)) * q11EdgeS000G031082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082P08AtanDown ^ 2)) * q11EdgeS000G031082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082P08AtanDown ^ 2)) * q11EdgeS000G031082P08AtanH6)) = q11EdgeS000G031082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P08AtanDown ^ 2) 5 0 q11EdgeS000G031082P08AtanH6 q11EdgeS000G031082P08AtanH5 q11EdgeS000G031082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5861467fde3a5756 : q11EdgeS000G031082P08AtanH4 = N3.frac (13273233399004053071177567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G031082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P08AtanH4_exact : hsum (-q11EdgeS000G031082P08AtanDown ^ 2) 4 2 = q11EdgeS000G031082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G031082P08AtanDown = N3.frac (52652547429) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52652547429 : Int) * (52652547429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2772290750763094510041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P08AtanDown ^ 2) = (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) := pow_two q11EdgeS000G031082P08AtanDown
  have hBridge8 : (q11EdgeS000G031082P08AtanDown ^ 2) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P08AtanDown ^ 2)) = N3.frac (-2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P08AtanH4 = N3.frac (13273233399004053071177567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5861467fde3a5756
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2772290750763094510041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2772290750763094510041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P08AtanDown ^ 2)) * q11EdgeS000G031082P08AtanH5) = N3.frac (-2772290750763094510041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2772290750763094510041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13273233399004053071177567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082P08AtanDown ^ 2)) * q11EdgeS000G031082P08AtanH5)) = N3.frac (13273233399004053071177567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13273233399004053071177567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13273233399004053071177567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082P08AtanDown ^ 2)) * q11EdgeS000G031082P08AtanH5)) = q11EdgeS000G031082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P08AtanDown ^ 2) 4 1 q11EdgeS000G031082P08AtanH5 q11EdgeS000G031082P08AtanH4 q11EdgeS000G031082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3652ec171d5a6ce6 : q11EdgeS000G031082P08AtanH3 = N3.frac (16047897917829548645845749552238968705379543733655) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G031082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P08AtanH3_exact : hsum (-q11EdgeS000G031082P08AtanDown ^ 2) 3 3 = q11EdgeS000G031082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G031082P08AtanDown = N3.frac (52652547429) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52652547429 : Int) * (52652547429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2772290750763094510041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P08AtanDown ^ 2) = (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) := pow_two q11EdgeS000G031082P08AtanDown
  have hBridge8 : (q11EdgeS000G031082P08AtanDown ^ 2) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P08AtanDown ^ 2)) = N3.frac (-2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P08AtanH3 = N3.frac (16047897917829548645845749552238968705379543733655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3652ec171d5a6ce6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P08AtanH4 = N3.frac (13273233399004053071177567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5861467fde3a5756
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2772290750763094510041 : Int) * (13273233399004053071177567 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4088584687197636342111943948592072976530605583 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P08AtanDown ^ 2)) * q11EdgeS000G031082P08AtanH4) = N3.frac (-4088584687197636342111943948592072976530605583) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4088584687197636342111943948592072976530605583 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16047897917829548645845749552238968705379543733655 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082P08AtanDown ^ 2)) * q11EdgeS000G031082P08AtanH4)) = N3.frac (16047897917829548645845749552238968705379543733655) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16047897917829548645845749552238968705379543733655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16047897917829548645845749552238968705379543733655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082P08AtanDown ^ 2)) * q11EdgeS000G031082P08AtanH4)) = q11EdgeS000G031082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P08AtanDown ^ 2) 3 2 q11EdgeS000G031082P08AtanH4 q11EdgeS000G031082P08AtanH3 q11EdgeS000G031082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ede57e856bb99079 : q11EdgeS000G031082P08AtanH2 = N3.frac (135824776793101647474982170952642012858635803182968604999375539529396073477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G031082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P08AtanH2_exact : hsum (-q11EdgeS000G031082P08AtanDown ^ 2) 2 4 = q11EdgeS000G031082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G031082P08AtanDown = N3.frac (52652547429) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52652547429 : Int) * (52652547429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2772290750763094510041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P08AtanDown ^ 2) = (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) := pow_two q11EdgeS000G031082P08AtanDown
  have hBridge8 : (q11EdgeS000G031082P08AtanDown ^ 2) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P08AtanDown ^ 2)) = N3.frac (-2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P08AtanH2 = N3.frac (135824776793101647474982170952642012858635803182968604999375539529396073477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ede57e856bb99079
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P08AtanH3 = N3.frac (16047897917829548645845749552238968705379543733655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3652ec171d5a6ce6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2772290750763094510041 : Int) * (16047897917829548645845749552238968705379543733655 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-44489438966789180586347320912542572016091375290810955197627594027129855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P08AtanDown ^ 2)) * q11EdgeS000G031082P08AtanH3) = N3.frac (-44489438966789180586347320912542572016091375290810955197627594027129855) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-44489438966789180586347320912542572016091375290810955197627594027129855 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135824776793101647474982170952642012858635803182968604999375539529396073477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082P08AtanDown ^ 2)) * q11EdgeS000G031082P08AtanH3)) = N3.frac (135824776793101647474982170952642012858635803182968604999375539529396073477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135824776793101647474982170952642012858635803182968604999375539529396073477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135824776793101647474982170952642012858635803182968604999375539529396073477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082P08AtanDown ^ 2)) * q11EdgeS000G031082P08AtanH3)) = q11EdgeS000G031082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P08AtanDown ^ 2) 2 3 q11EdgeS000G031082P08AtanH3 q11EdgeS000G031082P08AtanH2 q11EdgeS000G031082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2124935edcc7910f : q11EdgeS000G031082P08AtanH1 = N3.frac (821225371512266449214274314821710885427468159245911925035993797511790130941442355872370721819734089) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G031082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P08AtanH1_exact : hsum (-q11EdgeS000G031082P08AtanDown ^ 2) 1 5 = q11EdgeS000G031082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G031082P08AtanDown = N3.frac (52652547429) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52652547429 : Int) * (52652547429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2772290750763094510041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P08AtanDown ^ 2) = (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) := pow_two q11EdgeS000G031082P08AtanDown
  have hBridge8 : (q11EdgeS000G031082P08AtanDown ^ 2) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P08AtanDown ^ 2)) = N3.frac (-2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P08AtanH1 = N3.frac (821225371512266449214274314821710885427468159245911925035993797511790130941442355872370721819734089) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2124935edcc7910f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P08AtanH2 = N3.frac (135824776793101647474982170952642012858635803182968604999375539529396073477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ede57e856bb99079
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2772290750763094510041 : Int) * (135824776793101647474982170952642012858635803182968604999375539529396073477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-376545772427977502603014017855559564857693953799797131205740499921487828034751962156560550282557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P08AtanDown ^ 2)) * q11EdgeS000G031082P08AtanH2) = N3.frac (-376545772427977502603014017855559564857693953799797131205740499921487828034751962156560550282557) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-376545772427977502603014017855559564857693953799797131205740499921487828034751962156560550282557 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821225371512266449214274314821710885427468159245911925035993797511790130941442355872370721819734089 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082P08AtanDown ^ 2)) * q11EdgeS000G031082P08AtanH2)) = N3.frac (821225371512266449214274314821710885427468159245911925035993797511790130941442355872370721819734089) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821225371512266449214274314821710885427468159245911925035993797511790130941442355872370721819734089 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821225371512266449214274314821710885427468159245911925035993797511790130941442355872370721819734089 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082P08AtanDown ^ 2)) * q11EdgeS000G031082P08AtanH2)) = q11EdgeS000G031082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P08AtanDown ^ 2) 1 4 q11EdgeS000G031082P08AtanH2 q11EdgeS000G031082P08AtanH1 q11EdgeS000G031082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4b67fa944ec70a4f : q11EdgeS000G031082P08AtanH0 = N3.frac (993407311229547992897129058349083762798757688830523852870832230152693704608433185302501874105757083943659214461984331453877) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G031082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P08AtanH0_exact : hsum (-q11EdgeS000G031082P08AtanDown ^ 2) 0 6 = q11EdgeS000G031082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G031082P08AtanDown = N3.frac (52652547429) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52652547429 : Int) * (52652547429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2772290750763094510041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P08AtanDown ^ 2) = (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) := pow_two q11EdgeS000G031082P08AtanDown
  have hBridge8 : (q11EdgeS000G031082P08AtanDown ^ 2) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P08AtanDown ^ 2)) = N3.frac (-2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P08AtanH0 = N3.frac (993407311229547992897129058349083762798757688830523852870832230152693704608433185302501874105757083943659214461984331453877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4b67fa944ec70a4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P08AtanH1 = N3.frac (821225371512266449214274314821710885427468159245911925035993797511790130941442355872370721819734089) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2124935edcc7910f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2772290750763094510041 : Int) * (821225371512266449214274314821710885427468159245911925035993797511790130941442355872370721819734089 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-758891833911814120399822872075808818179041408727199568971622115455629868050674629911586907095981159163506747523453495883 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P08AtanDown ^ 2)) * q11EdgeS000G031082P08AtanH1) = N3.frac (-758891833911814120399822872075808818179041408727199568971622115455629868050674629911586907095981159163506747523453495883) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-758891833911814120399822872075808818179041408727199568971622115455629868050674629911586907095981159163506747523453495883 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993407311229547992897129058349083762798757688830523852870832230152693704608433185302501874105757083943659214461984331453877 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082P08AtanDown ^ 2)) * q11EdgeS000G031082P08AtanH1)) = N3.frac (993407311229547992897129058349083762798757688830523852870832230152693704608433185302501874105757083943659214461984331453877) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993407311229547992897129058349083762798757688830523852870832230152693704608433185302501874105757083943659214461984331453877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993407311229547992897129058349083762798757688830523852870832230152693704608433185302501874105757083943659214461984331453877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082P08AtanDown ^ 2)) * q11EdgeS000G031082P08AtanH1)) = q11EdgeS000G031082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P08AtanDown ^ 2) 0 5 q11EdgeS000G031082P08AtanH1 q11EdgeS000G031082P08AtanH0 q11EdgeS000G031082P08AtanH1_exact hBridge33
theorem q11EdgeS000G031082P08AtanP0_exact : (q11EdgeS000G031082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G031082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G031082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f17ebecd58db3cd0 : q11EdgeS000G031082P08AtanP1 = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G031082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P08AtanP1_exact : (q11EdgeS000G031082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G031082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G031082P08AtanP1 = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f17ebecd58db3cd0
  have hBridge2 : q11EdgeS000G031082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082P08AtanDown = N3.frac (52652547429) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52652547429 : Int) * (52652547429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2772290750763094510041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P08AtanDown ^ 2) = (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) := pow_two q11EdgeS000G031082P08AtanDown
  have hBridge10 : (q11EdgeS000G031082P08AtanDown ^ 2) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2772290750763094510041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2772290750763094510041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P08AtanP0 * (q11EdgeS000G031082P08AtanDown ^ 2)) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2772290750763094510041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2772290750763094510041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P08AtanP0 * (q11EdgeS000G031082P08AtanDown ^ 2)) = q11EdgeS000G031082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P08AtanDown ^ 2) 0 q11EdgeS000G031082P08AtanP0 q11EdgeS000G031082P08AtanP1 q11EdgeS000G031082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ae891b8a7b90ba61 : q11EdgeS000G031082P08AtanP2 = N3.frac (7685596006766602203707206072754713849821681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G031082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P08AtanP2_exact : (q11EdgeS000G031082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G031082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G031082P08AtanP2 = N3.frac (7685596006766602203707206072754713849821681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ae891b8a7b90ba61
  have hBridge2 : q11EdgeS000G031082P08AtanP1 = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f17ebecd58db3cd0
  have hBridge3 : q11EdgeS000G031082P08AtanDown = N3.frac (52652547429) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52652547429 : Int) * (52652547429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2772290750763094510041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P08AtanDown ^ 2) = (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) := pow_two q11EdgeS000G031082P08AtanDown
  have hBridge10 : (q11EdgeS000G031082P08AtanDown ^ 2) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2772290750763094510041 : Int) * (2772290750763094510041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (7685596006766602203707206072754713849821681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P08AtanP1 * (q11EdgeS000G031082P08AtanDown ^ 2)) = N3.frac (7685596006766602203707206072754713849821681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7685596006766602203707206072754713849821681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (7685596006766602203707206072754713849821681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P08AtanP1 * (q11EdgeS000G031082P08AtanDown ^ 2)) = q11EdgeS000G031082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P08AtanDown ^ 2) 1 q11EdgeS000G031082P08AtanP1 q11EdgeS000G031082P08AtanP2 q11EdgeS000G031082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_61af6925848fd70a : q11EdgeS000G031082P08AtanP3 = N3.frac (21306706723660824817423729533122021516667313550153582517913998921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G031082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P08AtanP3_exact : (q11EdgeS000G031082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G031082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G031082P08AtanP3 = N3.frac (21306706723660824817423729533122021516667313550153582517913998921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_61af6925848fd70a
  have hBridge2 : q11EdgeS000G031082P08AtanP2 = N3.frac (7685596006766602203707206072754713849821681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ae891b8a7b90ba61
  have hBridge3 : q11EdgeS000G031082P08AtanDown = N3.frac (52652547429) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52652547429 : Int) * (52652547429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2772290750763094510041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P08AtanDown ^ 2) = (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) := pow_two q11EdgeS000G031082P08AtanDown
  have hBridge10 : (q11EdgeS000G031082P08AtanDown ^ 2) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7685596006766602203707206072754713849821681 : Int) * (2772290750763094510041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (21306706723660824817423729533122021516667313550153582517913998921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P08AtanP2 * (q11EdgeS000G031082P08AtanDown ^ 2)) = N3.frac (21306706723660824817423729533122021516667313550153582517913998921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21306706723660824817423729533122021516667313550153582517913998921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (21306706723660824817423729533122021516667313550153582517913998921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P08AtanP2 * (q11EdgeS000G031082P08AtanDown ^ 2)) = q11EdgeS000G031082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P08AtanDown ^ 2) 2 q11EdgeS000G031082P08AtanP2 q11EdgeS000G031082P08AtanP3 q11EdgeS000G031082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f436a40ccbb8c40c : q11EdgeS000G031082P08AtanP4 = N3.frac (59068385979226741706593481711093893039922414872769141242528856836006726861995497665761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G031082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P08AtanP4_exact : (q11EdgeS000G031082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G031082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G031082P08AtanP4 = N3.frac (59068385979226741706593481711093893039922414872769141242528856836006726861995497665761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f436a40ccbb8c40c
  have hBridge2 : q11EdgeS000G031082P08AtanP3 = N3.frac (21306706723660824817423729533122021516667313550153582517913998921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_61af6925848fd70a
  have hBridge3 : q11EdgeS000G031082P08AtanDown = N3.frac (52652547429) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52652547429 : Int) * (52652547429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2772290750763094510041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P08AtanDown ^ 2) = (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) := pow_two q11EdgeS000G031082P08AtanDown
  have hBridge10 : (q11EdgeS000G031082P08AtanDown ^ 2) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21306706723660824817423729533122021516667313550153582517913998921 : Int) * (2772290750763094510041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (59068385979226741706593481711093893039922414872769141242528856836006726861995497665761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P08AtanP3 * (q11EdgeS000G031082P08AtanDown ^ 2)) = N3.frac (59068385979226741706593481711093893039922414872769141242528856836006726861995497665761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59068385979226741706593481711093893039922414872769141242528856836006726861995497665761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (59068385979226741706593481711093893039922414872769141242528856836006726861995497665761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P08AtanP3 * (q11EdgeS000G031082P08AtanDown ^ 2)) = q11EdgeS000G031082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P08AtanDown ^ 2) 3 q11EdgeS000G031082P08AtanP3 q11EdgeS000G031082P08AtanP4 q11EdgeS000G031082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_62b2b68d5ad5c3f5 : q11EdgeS000G031082P08AtanP5 = N3.frac (163754740112714749243559027824597585161557780092887172382095555603907599776363031442170379725551849476406201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G031082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P08AtanP5_exact : (q11EdgeS000G031082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G031082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G031082P08AtanP5 = N3.frac (163754740112714749243559027824597585161557780092887172382095555603907599776363031442170379725551849476406201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_62b2b68d5ad5c3f5
  have hBridge2 : q11EdgeS000G031082P08AtanP4 = N3.frac (59068385979226741706593481711093893039922414872769141242528856836006726861995497665761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f436a40ccbb8c40c
  have hBridge3 : q11EdgeS000G031082P08AtanDown = N3.frac (52652547429) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52652547429 : Int) * (52652547429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2772290750763094510041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P08AtanDown ^ 2) = (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) := pow_two q11EdgeS000G031082P08AtanDown
  have hBridge10 : (q11EdgeS000G031082P08AtanDown ^ 2) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59068385979226741706593481711093893039922414872769141242528856836006726861995497665761 : Int) * (2772290750763094510041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (163754740112714749243559027824597585161557780092887172382095555603907599776363031442170379725551849476406201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P08AtanP4 * (q11EdgeS000G031082P08AtanDown ^ 2)) = N3.frac (163754740112714749243559027824597585161557780092887172382095555603907599776363031442170379725551849476406201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (163754740112714749243559027824597585161557780092887172382095555603907599776363031442170379725551849476406201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (163754740112714749243559027824597585161557780092887172382095555603907599776363031442170379725551849476406201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P08AtanP4 * (q11EdgeS000G031082P08AtanDown ^ 2)) = q11EdgeS000G031082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P08AtanDown ^ 2) 4 q11EdgeS000G031082P08AtanP4 q11EdgeS000G031082P08AtanP5 q11EdgeS000G031082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c7d9ce58f67c5e07 : q11EdgeS000G031082P08AtanP6 = N3.frac (453975751408093399889691540605532359528597469678895954816832334694832817559120842425468172288443414491146162899480322341589164241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G031082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P08AtanP6_exact : (q11EdgeS000G031082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G031082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G031082P08AtanP6 = N3.frac (453975751408093399889691540605532359528597469678895954816832334694832817559120842425468172288443414491146162899480322341589164241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c7d9ce58f67c5e07
  have hBridge2 : q11EdgeS000G031082P08AtanP5 = N3.frac (163754740112714749243559027824597585161557780092887172382095555603907599776363031442170379725551849476406201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_62b2b68d5ad5c3f5
  have hBridge3 : q11EdgeS000G031082P08AtanDown = N3.frac (52652547429) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52652547429 : Int) * (52652547429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2772290750763094510041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P08AtanDown ^ 2) = (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanDown) := pow_two q11EdgeS000G031082P08AtanDown
  have hBridge10 : (q11EdgeS000G031082P08AtanDown ^ 2) = N3.frac (2772290750763094510041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (163754740112714749243559027824597585161557780092887172382095555603907599776363031442170379725551849476406201 : Int) * (2772290750763094510041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (453975751408093399889691540605532359528597469678895954816832334694832817559120842425468172288443414491146162899480322341589164241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P08AtanP5 * (q11EdgeS000G031082P08AtanDown ^ 2)) = N3.frac (453975751408093399889691540605532359528597469678895954816832334694832817559120842425468172288443414491146162899480322341589164241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (453975751408093399889691540605532359528597469678895954816832334694832817559120842425468172288443414491146162899480322341589164241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (453975751408093399889691540605532359528597469678895954816832334694832817559120842425468172288443414491146162899480322341589164241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P08AtanP5 * (q11EdgeS000G031082P08AtanDown ^ 2)) = q11EdgeS000G031082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P08AtanDown ^ 2) 5 q11EdgeS000G031082P08AtanP5 q11EdgeS000G031082P08AtanP6 q11EdgeS000G031082P08AtanP5_exact hBridge19
def q11EdgeS000G031082P08AtanSeries : QI := ⟨((822033933220585805585335919539676172506753101927915931550370927112865725118044321952856912007441791658477957991166343087134943126242847996671300975143788163339 : Rat) / (5005 * 2 ^ 520)), ((822033933236210175484961893283265546200330250921099058957203040393358974940088550252224958109275832563347456296173246437287600103745395402849632105528701013749 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G031082P08AtanShifted : QI := ⟨((822033933220585805585335919539676172506753101927915931550370927112865725118044321952856912007441791658477957991166343087134943126242847996671300975143788163339 : Rat) / (5005 * 2 ^ 520)), ((822033933236210175484961893283265546200330250921099058957203040393358974940088550252224958109275832563347456296173246437287600103745395402849632105528701013749 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G031082P08AtanPositive : QI := ⟨((499018124312286480181097875128378318379570425170739378808387258415625744451317215492645245190027212146451333974858790175771536715539999767113464692672566578289132503786187423 : Rat) / (95462799072265625 * 2 ^ 520)), ((499018124312584491388402290916379829529020501898447986673490330057042987622190713500084422802028578041857161035725782238708435463437881306312680009544807929533388190145451361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G031082P08AtanValue : QI := ⟨((1674496470809 : Rat) / 1099511627776), ((1674496470811 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_05aa0caf26373afc : q11EdgeS000G031082P08AtanSeries.lo = N3.frac (822033933220585805585335919539676172506753101927915931550370927112865725118044321952856912007441791658477957991166343087134943126242847996671300975143788163339) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8bafaed920a44a7 : q11EdgeS000G031082P08AtanSeries.hi = N3.frac (822033933236210175484961893283265546200330250921099058957203040393358974940088550252224958109275832563347456296173246437287600103745395402849632105528701013749) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P08AtanSeries_exact : atser q11EdgeS000G031082P08AtanRatio = q11EdgeS000G031082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G031082P08AtanRatio q11EdgeS000G031082P08AtanDown q11EdgeS000G031082P08AtanUp q11EdgeS000G031082P08AtanH0 q11EdgeS000G031082P08AtanP6 q11EdgeS000G031082P08AtanSeries
    q11EdgeS000G031082P08AtanDown_exact q11EdgeS000G031082P08AtanUp_exact q11EdgeS000G031082P08AtanH0_exact q11EdgeS000G031082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P08AtanDown = N3.frac (52652547429) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G031082P08AtanUp = N3.frac (26326273715) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G031082P08AtanH0 = N3.frac (993407311229547992897129058349083762798757688830523852870832230152693704608433185302501874105757083943659214461984331453877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4b67fa944ec70a4f
  have hBridge7 : q11EdgeS000G031082P08AtanP6 = N3.frac (453975751408093399889691540605532359528597469678895954816832334694832817559120842425468172288443414491146162899480322341589164241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c7d9ce58f67c5e07
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (52652547429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52652547429 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G031082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (52652547429 : Int) * (993407311229547992897129058349083762798757688830523852870832230152693704608433185302501874105757083943659214461984331453877 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (52305425570829140002247842862659241259455374993427580706197311808816549194005244162517525638714761824296251153272512729330115268432233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanH0) = N3.frac (52305425570829140002247842862659241259455374993427580706197311808816549194005244162517525638714761824296251153272512729330115268432233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (52652547429 : Int) * (453975751408093399889691540605532359528597469678895954816832334694832817559120842425468172288443414491146162899480322341589164241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (23902979782630551272153847209912871939873758354117458661349505510060487167757314167349398338947210350077779242636247831542731809431723286389 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanP6) = N3.frac (23902979782630551272153847209912871939873758354117458661349505510060487167757314167349398338947210350077779242636247831542731809431723286389) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (23902979782630551272153847209912871939873758354117458661349505510060487167757314167349398338947210350077779242636247831542731809431723286389 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (23902979782630551272153847209912871939873758354117458661349505510060487167757314167349398338947210350077779242636247831542731809431723286389 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanP6) / (13 : Rat)) = N3.frac (23902979782630551272153847209912871939873758354117458661349505510060487167757314167349398338947210350077779242636247831542731809431723286389) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((52305425570829140002247842862659241259455374993427580706197311808816549194005244162517525638714761824296251153272512729330115268432233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (23902979782630551272153847209912871939873758354117458661349505510060487167757314167349398338947210350077779242636247831542731809431723286389 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (822033933220585805585335919539676172506753101927915931550370927112865725118044321952856912007441791658477957991166343087134943126242847996671300975143788163339 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanH0) - ((q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanP6) / (13 : Rat))) = N3.frac (822033933220585805585335919539676172506753101927915931550370927112865725118044321952856912007441791658477957991166343087134943126242847996671300975143788163339) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((52305425570829140002247842862659241259455374993427580706197311808816549194005244162517525638714761824296251153272512729330115268432233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (23902979782630551272153847209912871939873758354117458661349505510060487167757314167349398338947210350077779242636247831542731809431723286389 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (822033933220585823990630352165200652065215453560827325253164859783308894357163564699432031180573700517514678980518312647024959956153678284574794237570718682869 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanH0) + ((q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanP6) / (13 : Rat))) = N3.frac (822033933220585823990630352165200652065215453560827325253164859783308894357163564699432031180573700517514678980518312647024959956153678284574794237570718682869) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((26326273715 : Int) * 1099511627776 - (52652547429 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G031082P08AtanUp - q11EdgeS000G031082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((822033933220585823990630352165200652065215453560827325253164859783308894357163564699432031180573700517514678980518312647024959956153678284574794237570718682869 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (822033933236210175484961893283265546200330250921099058957203040393358974940088550252224958109275832563347456296173246437287600103745395402849632105528701013749 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanH0) + ((q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G031082P08AtanUp - q11EdgeS000G031082P08AtanDown)) = N3.frac (822033933236210175484961893283265546200330250921099058957203040393358974940088550252224958109275832563347456296173246437287600103745395402849632105528701013749) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G031082P08AtanSeries.lo = N3.frac (822033933220585805585335919539676172506753101927915931550370927112865725118044321952856912007441791658477957991166343087134943126242847996671300975143788163339) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05aa0caf26373afc
  have hBridge52 : q11EdgeS000G031082P08AtanSeries.hi = N3.frac (822033933236210175484961893283265546200330250921099058957203040393358974940088550252224958109275832563347456296173246437287600103745395402849632105528701013749) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8bafaed920a44a7
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (822033933220585805585335919539676172506753101927915931550370927112865725118044321952856912007441791658477957991166343087134943126242847996671300975143788163339 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (822033933220585805585335919539676172506753101927915931550370927112865725118044321952856912007441791658477957991166343087134943126242847996671300975143788163339 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanH0) - ((q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanP6) / (13 : Rat))) = q11EdgeS000G031082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (822033933236210175484961893283265546200330250921099058957203040393358974940088550252224958109275832563347456296173246437287600103745395402849632105528701013749 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (822033933236210175484961893283265546200330250921099058957203040393358974940088550252224958109275832563347456296173246437287600103745395402849632105528701013749 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanH0) + ((q11EdgeS000G031082P08AtanDown * q11EdgeS000G031082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G031082P08AtanUp - q11EdgeS000G031082P08AtanDown)) = q11EdgeS000G031082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0653bf0af06948cd : q11EdgeS000G031082P08AtanShifted.lo = N3.frac (822033933220585805585335919539676172506753101927915931550370927112865725118044321952856912007441791658477957991166343087134943126242847996671300975143788163339) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_20d1913385c3b297 : q11EdgeS000G031082P08AtanShifted.hi = N3.frac (822033933236210175484961893283265546200330250921099058957203040393358974940088550252224958109275832563347456296173246437287600103745395402849632105528701013749) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P08AtanShifted_exact : atanS q11EdgeS000G031082P08AtanReduced = q11EdgeS000G031082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G031082P08AtanReduced q11EdgeS000G031082P08AtanRatio q11EdgeS000G031082P08AtanIndex q11EdgeS000G031082P08AtanSeries q11EdgeS000G031082P08AtanShifted
    q11EdgeS000G031082P08AtanIndex_exact q11EdgeS000G031082P08AtanRatio_exact q11EdgeS000G031082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P08AtanSeries.lo = N3.frac (822033933220585805585335919539676172506753101927915931550370927112865725118044321952856912007441791658477957991166343087134943126242847996671300975143788163339) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05aa0caf26373afc
  have hBridge5 : q11EdgeS000G031082P08AtanSeries.hi = N3.frac (822033933236210175484961893283265546200330250921099058957203040393358974940088550252224958109275832563347456296173246437287600103745395402849632105528701013749) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8bafaed920a44a7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (822033933220585805585335919539676172506753101927915931550370927112865725118044321952856912007441791658477957991166343087134943126242847996671300975143788163339 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (822033933220585805585335919539676172506753101927915931550370927112865725118044321952856912007441791658477957991166343087134943126242847996671300975143788163339 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G031082P08AtanSeries.lo) = N3.frac (822033933220585805585335919539676172506753101927915931550370927112865725118044321952856912007441791658477957991166343087134943126242847996671300975143788163339) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (822033933236210175484961893283265546200330250921099058957203040393358974940088550252224958109275832563347456296173246437287600103745395402849632105528701013749 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (822033933236210175484961893283265546200330250921099058957203040393358974940088550252224958109275832563347456296173246437287600103745395402849632105528701013749 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G031082P08AtanSeries.hi) = N3.frac (822033933236210175484961893283265546200330250921099058957203040393358974940088550252224958109275832563347456296173246437287600103745395402849632105528701013749) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G031082P08AtanShifted.lo = N3.frac (822033933220585805585335919539676172506753101927915931550370927112865725118044321952856912007441791658477957991166343087134943126242847996671300975143788163339) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0653bf0af06948cd
  have hBridge17 : q11EdgeS000G031082P08AtanShifted.hi = N3.frac (822033933236210175484961893283265546200330250921099058957203040393358974940088550252224958109275832563347456296173246437287600103745395402849632105528701013749) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20d1913385c3b297
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (822033933220585805585335919539676172506753101927915931550370927112865725118044321952856912007441791658477957991166343087134943126242847996671300975143788163339 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (822033933220585805585335919539676172506753101927915931550370927112865725118044321952856912007441791658477957991166343087134943126242847996671300975143788163339 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G031082P08AtanSeries.lo) = q11EdgeS000G031082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (822033933236210175484961893283265546200330250921099058957203040393358974940088550252224958109275832563347456296173246437287600103745395402849632105528701013749 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (822033933236210175484961893283265546200330250921099058957203040393358974940088550252224958109275832563347456296173246437287600103745395402849632105528701013749 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G031082P08AtanSeries.hi) = q11EdgeS000G031082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G031082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a7f2d782155eed43 : q11EdgeS000G031082P08AtanPositive.lo = N3.frac (499018124312286480181097875128378318379570425170739378808387258415625744451317215492645245190027212146451333974858790175771536715539999767113464692672566578289132503786187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3a88920262993825 : q11EdgeS000G031082P08AtanPositive.hi = N3.frac (499018124312584491388402290916379829529020501898447986673490330057042987622190713500084422802028578041857161035725782238708435463437881306312680009544807929533388190145451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P08AtanPositive_exact : atanP q11EdgeS000G031082P08AtanMagnitude = q11EdgeS000G031082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G031082P08AtanMagnitude q11EdgeS000G031082P08AtanReduced q11EdgeS000G031082P08AtanShifted q11EdgeS000G031082P08AtanPositive
    q11EdgeS000G031082P08AtanReduced_exact q11EdgeS000G031082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P08AtanMagnitude = N3.frac (5777911819651894912799) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (1 : Int) * 276688093550000000000 < (5777911819651894912799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501223726101894912798 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G031082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G031082P08AtanShifted.lo = N3.frac (822033933220585805585335919539676172506753101927915931550370927112865725118044321952856912007441791658477957991166343087134943126242847996671300975143788163339) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0653bf0af06948cd
  have hBridge24 : q11EdgeS000G031082P08AtanShifted.hi = N3.frac (822033933236210175484961893283265546200330250921099058957203040393358974940088550252224958109275832563347456296173246437287600103745395402849632105528701013749) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20d1913385c3b297
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (822033933236210175484961893283265546200330250921099058957203040393358974940088550252224958109275832563347456296173246437287600103745395402849632105528701013749 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (499018124312286480181097875128378318379570425170739378808387258415625744451317215492645245190027212146451333974858790175771536715539999767113464692672566578289132503786187423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082P08AtanShifted.hi) = N3.frac (499018124312286480181097875128378318379570425170739378808387258415625744451317215492645245190027212146451333974858790175771536715539999767113464692672566578289132503786187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (822033933220585805585335919539676172506753101927915931550370927112865725118044321952856912007441791658477957991166343087134943126242847996671300975143788163339 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (499018124312584491388402290916379829529020501898447986673490330057042987622190713500084422802028578041857161035725782238708435463437881306312680009544807929533388190145451361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082P08AtanShifted.lo) = N3.frac (499018124312584491388402290916379829529020501898447986673490330057042987622190713500084422802028578041857161035725782238708435463437881306312680009544807929533388190145451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G031082P08AtanPositive.lo = N3.frac (499018124312286480181097875128378318379570425170739378808387258415625744451317215492645245190027212146451333974858790175771536715539999767113464692672566578289132503786187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7f2d782155eed43
  have hBridge46 : q11EdgeS000G031082P08AtanPositive.hi = N3.frac (499018124312584491388402290916379829529020501898447986673490330057042987622190713500084422802028578041857161035725782238708435463437881306312680009544807929533388190145451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a88920262993825
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (499018124312286480181097875128378318379570425170739378808387258415625744451317215492645245190027212146451333974858790175771536715539999767113464692672566578289132503786187423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (499018124312286480181097875128378318379570425170739378808387258415625744451317215492645245190027212146451333974858790175771536715539999767113464692672566578289132503786187423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082P08AtanShifted.hi) = q11EdgeS000G031082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (499018124312584491388402290916379829529020501898447986673490330057042987622190713500084422802028578041857161035725782238708435463437881306312680009544807929533388190145451361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (499018124312584491388402290916379829529020501898447986673490330057042987622190713500084422802028578041857161035725782238708435463437881306312680009544807929533388190145451361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082P08AtanShifted.lo) = q11EdgeS000G031082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G031082P08AtanValue_exact : atanI q11EdgeS000G031082P08AtanArgument = q11EdgeS000G031082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G031082P08AtanArgument q11EdgeS000G031082P08AtanMagnitude q11EdgeS000G031082P08AtanPositive q11EdgeS000G031082P08AtanValue
    q11EdgeS000G031082P08AtanMagnitude_exact q11EdgeS000G031082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P08AtanArgument = N3.frac (5777911819651894912799) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (0 : Int) * 276688093550000000000 ≤ (5777911819651894912799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5777911819651894912799 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G031082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082P08AtanPositive.lo = N3.frac (499018124312286480181097875128378318379570425170739378808387258415625744451317215492645245190027212146451333974858790175771536715539999767113464692672566578289132503786187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7f2d782155eed43
  have hBridge10 : q11EdgeS000G031082P08AtanPositive.hi = N3.frac (499018124312584491388402290916379829529020501898447986673490330057042987622190713500084422802028578041857161035725782238708435463437881306312680009544807929533388190145451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a88920262993825
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1674496470809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (499018124312286480181097875128378318379570425170739378808387258415625744451317215492645245190027212146451333974858790175771536715539999767113464692672566578289132503786187423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 136617736955684209930599898768778503963174509760569853444636145618034251932040764651157318425923665688763868588918418130146770555545816824582175989647702008901416527748661248 rfl
  have hInt13 : (499018124312286480181097875128378318379570425170739378808387258415625744451317215492645245190027212146451333974858790175771536715539999767113464692672566578289132503786187423 : Int) * 1099511627776 < ((1674496470809 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 191048662894719591257720389883664171173711359048340931982641320328388741088067158292658017815899340442039888492250344977875876824697311020056009622048835591098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G031082P08AtanPositive.lo) = N3.frac (1674496470809) 1099511627776 := root129_rdn_cert (1674496470809 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1674496470811 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (499018124312584491388402290916379829529020501898447986673490330057042987622190713500084422802028578041857161035725782238708435463437881306312680009544807929533388190145451361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 136618124744049592960534863996002498957275597318013594489575898073150764850475575193740350977133331367376384456371436496620112562252273576053715514060497087319828135344603135 rfl
  have hInt17 : (499018124312584491388402290916379829529020501898447986673490330057042987622190713500084422802028578041857161035725782238708435463437881306312680009544807929533388190145451361 : Int) * 1099511627776 ≤ (1674496470811 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 191048275106354208227785424656440176179610271490897190937701567873272228169632347750074985264689674763427372624797326611402534817990854268584470097636040512680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G031082P08AtanPositive.hi) = N3.frac (1674496470811) 1099511627776 := root129_rup_cert (1674496470811 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G031082P08AtanValue.lo = N3.frac (1674496470809) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G031082P08AtanValue.hi = N3.frac (1674496470811) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1674496470809 : Int) * 1099511627776 = (1674496470809 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G031082P08AtanPositive.lo) = q11EdgeS000G031082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1674496470811 : Int) * 1099511627776 = (1674496470811 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G031082P08AtanPositive.hi) = q11EdgeS000G031082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G031082P08 : EV := ⟨⟨((-248222354845 : Rat) / 274877906944), ((-124111177173 : Rat) / 137438953472)⟩, ⟨((159611633895 : Rat) / 1099511627776), ((319223271245 : Rat) / 2199023255552)⟩, ⟨((1674496470809 : Rat) / 1099511627776), ((1674496470811 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G031082P08AtU_exact : edge q11EdgeS000G031082P08U q11EdgeS000G031082Y = q11EdgeS000G031082P08 := by
  refine q11Edge082_exact q11EdgeS000G031082P08U q11EdgeS000G031082Y q11EdgeS000G031082P08LogArgument q11EdgeS000G031082P08AtanArgument q11EdgeS000G031082P08LogValue q11EdgeS000G031082P08AtanValue q11EdgeS000G031082P08
    q11EdgeS000G031082P08LogArgument_exact q11EdgeS000G031082P08AtanArgument_exact q11EdgeS000G031082P08LogValue_exact q11EdgeS000G031082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P08U = N3.frac (5777911819651894912799) (5002919711718401005000) := rfl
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
  have hInt18 : (0 : Int) * 5002919711718401005000 ≤ (5777911819651894912799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5777911819651894912799 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G031082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000583942343680201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000583942343680200 rfl
  have hInt22 : (0 : Int) * 1000583942343680201 ≤ (55337618710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55337618710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G031082P08LogValue.lo = N3.frac (159611633895) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G031082P08LogValue.hi = N3.frac (319223271245) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (159611633895 : Int) * (1099511627776 : Int) = (159611633895 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P08LogValue.lo) = N3.frac (159611633895) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (319223271245 : Int) * (2199023255552 : Int) = (319223271245 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P08LogValue.hi) = N3.frac (319223271245) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G031082P08AtanValue.lo = N3.frac (1674496470809) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G031082P08AtanValue.hi = N3.frac (1674496470811) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((159611633895 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-939899993881 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P08LogValue.lo) - (1 : Rat)) = N3.frac (-939899993881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5500768395864135751139464314880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5777911819651894912799 : Int) * (-939899993881 : Int) * (5500768395864135751139464314880000 : Int) = (-5430659283935773604089835128582919 : Int) * 5002919711718401005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P08LogValue.lo) - (1 : Rat))) = N3.frac (-5430659283935773604089835128582919) (5500768395864135751139464314880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (55337618710000000 : Int) * (1674496470809 : Int) * (8594950618537712111155412992 : Int) = (723926931506789744034296875 : Int) * 1000583942343680201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G031082Y * q11EdgeS000G031082P08AtanValue.lo) = N3.frac (723926931506789744034296875) (8594950618537712111155412992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5500768395864135751139464314880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5500768395864135751139464314880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5430659283935773604089835128582919 : Int) * 8594950618537712111155412992 + (723926931506789744034296875 : Int) * 5500768395864135751139464314880000) * (5500768395864135751139464314880000 : Int) = (-4967346047771428167907885128582919 : Int) * 5500768395864135751139464314880000 * 8594950618537712111155412992 := rfl
  have hBridge57 : ((q11EdgeS000G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P08AtanValue.lo)) = N3.frac (-4967346047771428167907885128582919) (5500768395864135751139464314880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((319223271245 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879799984307 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1879799984307) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5777911819651894912799 : Int) * (-1879799984307 : Int) * (11001536791728271502278928629760000 : Int) = (-10861318547908861871282373333445293 : Int) * 5002919711718401005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10861318547908861871282373333445293) (11001536791728271502278928629760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (55337618710000000 : Int) * (1674496470811 : Int) * (8594950618537712111155412992 : Int) = (723926931507654394326640625 : Int) * 1000583942343680201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G031082Y * q11EdgeS000G031082P08AtanValue.hi) = N3.frac (723926931507654394326640625) (8594950618537712111155412992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10861318547908861871282373333445293 : Int) * 8594950618537712111155412992 + (723926931507654394326640625 : Int) * 11001536791728271502278928629760000) * (11001536791728271502278928629760000 : Int) = (-9934692075579064246544273333445293 : Int) * 11001536791728271502278928629760000 * 8594950618537712111155412992 := rfl
  have hBridge77 : ((q11EdgeS000G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P08AtanValue.hi)) = N3.frac (-9934692075579064246544273333445293) (11001536791728271502278928629760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5500768395864135751139464314880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-992889419380 : Int) * 5500768395864135751139464314880000 ≤ (-4967346047771428167907885128582919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1552497233706674851604360494841856 rfl
  have hInt80 : (-4967346047771428167907885128582919 : Int) * 1099511627776 < ((-992889419380 : Int)+1) * 5500768395864135751139464314880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3948271162157460899535103820038143 rfl
  have hBridge81 : (rdn ((q11EdgeS000G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P08AtanValue.lo))) = N3.frac (-992889419380) 1099511627776 := root129_rdn_cert (-992889419380 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11001536791728271502278928629760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-992889417384 : Int)-1) * 11001536791728271502278928629760000 < (-9934692075579064246544273333445293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5460631626047191256899043702341631 rfl
  have hInt84 : (-9934692075579064246544273333445293 : Int) * 1099511627776 ≤ (-992889417384 : Int) * 11001536791728271502278928629760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5540905165681080245379884927418368 rfl
  have hBridge85 : (rup ((q11EdgeS000G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P08AtanValue.hi))) = N3.frac (-992889417384) 1099511627776 := root129_rup_cert (-992889417384 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G031082P08.g.lo = N3.frac (-248222354845) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-992889419380 : Int) * 274877906944 = (-248222354845 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P08AtanValue.lo))) = q11EdgeS000G031082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G031082P08.g.hi = N3.frac (-124111177173) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-992889417384 : Int) * 137438953472 = (-124111177173 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P08AtanValue.hi))) = q11EdgeS000G031082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G031082P08.l.lo = N3.frac (159611633895) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (159611633895 : Int) * 1099511627776 = (159611633895 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P08LogValue.lo) = q11EdgeS000G031082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G031082P08.l.hi = N3.frac (319223271245) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (319223271245 : Int) * 2199023255552 = (319223271245 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P08LogValue.hi) = q11EdgeS000G031082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G031082P08.a.lo = N3.frac (1674496470809) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1674496470809 : Int) * 1099511627776 = (1674496470809 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G031082P08AtanValue.lo = q11EdgeS000G031082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G031082P08.a.hi = N3.frac (1674496470811) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1674496470811 : Int) * 1099511627776 = (1674496470811 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G031082P08AtanValue.hi = q11EdgeS000G031082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G031082P08_exact : edge (q11EdgeS000G031082X - pinnedEdge 8) q11EdgeS000G031082Y = q11EdgeS000G031082P08 := by
  rw [q11EdgeS000G031082P08U_exact]
  exact q11EdgeS000G031082P08AtU_exact

end Li2Lean.P0.Q11Data
end
