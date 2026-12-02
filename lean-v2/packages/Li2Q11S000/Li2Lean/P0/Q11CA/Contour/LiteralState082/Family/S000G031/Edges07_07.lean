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
def q11EdgeS000G031082P07U : Rat := ((800409597952086879803 : Rat) / 625364963964800125625)
def q11EdgeS000G031082P07LogArgument : Rat := ((641851716698701573194471827975012169318809 : Rat) / 391081338154695759658586236156015781640625)
def q11EdgeS000G031082P07AtanArgument : Rat := ((800409597952086879803 : Rat) / 34586011693750000000)
theorem q11EdgeS000G031082P07U_exact : q11EdgeS000G031082X - pinnedEdge 7 = q11EdgeS000G031082P07U := by
  have hBridge1 : q11EdgeS000G031082X = N3.frac (12031561459299896169049) (5002919711718401005000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625364963964800125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031561459299896169049 : Int) * 32 - (36 : Int) * 5002919711718401005000) * (625364963964800125625 : Int) = (800409597952086879803 : Int) * 5002919711718401005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G031082X - pinnedEdge 7) = N3.frac (800409597952086879803) (625364963964800125625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G031082P07U = N3.frac (800409597952086879803) (625364963964800125625) := rfl
  have hInt9 : (625364963964800125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625364963964800125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (800409597952086879803 : Int) * 625364963964800125625 = (800409597952086879803 : Int) * 625364963964800125625 := rfl
  have hBridge12 : (q11EdgeS000G031082X - pinnedEdge 7) = q11EdgeS000G031082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G031082P07LogArgument_exact : q11EdgeS000G031082P07U ^ 2 + q11EdgeS000G031082Y ^ 2 = q11EdgeS000G031082P07LogArgument := by
  have hBridge1 : q11EdgeS000G031082P07U = N3.frac (800409597952086879803) (625364963964800125625) := rfl
  have hInt2 : (625364963964800125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625364963964800125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (391081338154695759658586236156015781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (800409597952086879803 : Int) * (800409597952086879803 : Int) * (391081338154695759658586236156015781640625 : Int) = (640655524493821361450682765475012169318809 : Int) * 625364963964800125625 * 625364963964800125625 := rfl
  have hBridge6 : (q11EdgeS000G031082P07U * q11EdgeS000G031082P07U) = N3.frac (640655524493821361450682765475012169318809) (391081338154695759658586236156015781640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P07U ^ 2) = (q11EdgeS000G031082P07U * q11EdgeS000G031082P07U) := pow_two q11EdgeS000G031082P07U
  have hBridge8 : (q11EdgeS000G031082P07U ^ 2) = N3.frac (640655524493821361450682765475012169318809) (391081338154695759658586236156015781640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt10 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001168225676021144725980764559400401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55337618710000000 : Int) * (55337618710000000 : Int) * (1001168225676021144725980764559400401 : Int) = (3062252044493342064100000000000000 : Int) * 1000583942343680201 * 1000583942343680201 := rfl
  have hBridge14 : (q11EdgeS000G031082Y * q11EdgeS000G031082Y) = N3.frac (3062252044493342064100000000000000) (1001168225676021144725980764559400401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G031082Y ^ 2) = (q11EdgeS000G031082Y * q11EdgeS000G031082Y) := pow_two q11EdgeS000G031082Y
  have hBridge16 : (q11EdgeS000G031082Y ^ 2) = N3.frac (3062252044493342064100000000000000) (1001168225676021144725980764559400401) := hBridge15.trans hBridge14
  have hInt17 : (391081338154695759658586236156015781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001168225676021144725980764559400401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391081338154695759658586236156015781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((640655524493821361450682765475012169318809 : Int) * 1001168225676021144725980764559400401 + (3062252044493342064100000000000000 : Int) * 391081338154695759658586236156015781640625) * (391081338154695759658586236156015781640625 : Int) = (641851716698701573194471827975012169318809 : Int) * 391081338154695759658586236156015781640625 * 1001168225676021144725980764559400401 := rfl
  have hBridge21 : ((q11EdgeS000G031082P07U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = N3.frac (641851716698701573194471827975012169318809) (391081338154695759658586236156015781640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G031082P07LogArgument = N3.frac (641851716698701573194471827975012169318809) (391081338154695759658586236156015781640625) := rfl
  have hInt23 : (391081338154695759658586236156015781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (391081338154695759658586236156015781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (641851716698701573194471827975012169318809 : Int) * 391081338154695759658586236156015781640625 = (641851716698701573194471827975012169318809 : Int) * 391081338154695759658586236156015781640625 := rfl
  have hBridge26 : ((q11EdgeS000G031082P07U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = q11EdgeS000G031082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G031082P07AtanArgument_exact : q11EdgeS000G031082P07U / q11EdgeS000G031082Y = q11EdgeS000G031082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G031082P07U = N3.frac (800409597952086879803) (625364963964800125625) := rfl
  have hBridge2 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt3 : (625364963964800125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34586011693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55337618710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (800409597952086879803 : Int) * 1000583942343680201 * (34586011693750000000 : Int) = (800409597952086879803 : Int) * 625364963964800125625 * (55337618710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G031082P07U / q11EdgeS000G031082Y) = N3.frac (800409597952086879803) (34586011693750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G031082P07AtanArgument = N3.frac (800409597952086879803) (34586011693750000000) := rfl
  have hInt10 : (34586011693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34586011693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800409597952086879803 : Int) * 34586011693750000000 = (800409597952086879803 : Int) * 34586011693750000000 := rfl
  have hBridge13 : (q11EdgeS000G031082P07U / q11EdgeS000G031082Y) = q11EdgeS000G031082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G031082P07LogK : Int := 1
def q11EdgeS000G031082P07LogDown : Rat := ((451135963907 : Rat) / 549755813888)
def q11EdgeS000G031082P07LogUp : Rat := ((902271927815 : Rat) / 1099511627776)
def q11EdgeS000G031082P07LogY : Rat := ((-98619849981 : Rat) / 1000891777795)
theorem q11EdgeS000G031082P07LogK_exact : logRed q11EdgeS000G031082P07LogArgument = q11EdgeS000G031082P07LogK := by
  have hBridge1 : q11EdgeS000G031082P07LogArgument = N3.frac (641851716698701573194471827975012169318809) (391081338154695759658586236156015781640625) := rfl
  have hInt2 : (391081338154695759658586236156015781640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-193541737413704337526840554083696199348411 : Int) * 641851716698701573194471827975012169318809 + (317645165576008863857713139288650521621508 : Int) * 391081338154695759658586236156015781640625 = 1 := rfl
  have hBridge4 : q11EdgeS000G031082P07LogArgument.num = (641851716698701573194471827975012169318809 : Int) ∧ q11EdgeS000G031082P07LogArgument.den = (391081338154695759658586236156015781640625 : Nat) := N3.canonical hInt2 (-193541737413704337526840554083696199348411) (317645165576008863857713139288650521621508) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 641851716698701573194471827975012169318809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (641851716698701573194471827975012169318809 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 641851716698701573194471827975012169318809 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 391081338154695759658586236156015781640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (391081338154695759658586236156015781640625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 391081338154695759658586236156015781640625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (391081338154695759658586236156015781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391081338154695759658586236156015781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (641851716698701573194471827975012169318809 : Int) * 1 * (391081338154695759658586236156015781640625 : Int) = (641851716698701573194471827975012169318809 : Int) * 391081338154695759658586236156015781640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G031082P07LogArgument / pow2z (0 : Int)) = N3.frac (641851716698701573194471827975012169318809) (391081338154695759658586236156015781640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (391081338154695759658586236156015781640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391081338154695759658586236156015781640624 rfl
  have hInt41 : (4 : Int) * 391081338154695759658586236156015781640625 < (641851716698701573194471827975012169318809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361229797477321680949070539300973381393926 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G031082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G031082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G031082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 641851716698701573194471827975012169318809 : Int) - (Nat.log2 391081338154695759658586236156015781640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G031082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G031082P07LogDown_exact : rdn (q11EdgeS000G031082P07LogArgument / pow2z q11EdgeS000G031082P07LogK) = q11EdgeS000G031082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G031082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G031082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P07LogArgument = N3.frac (641851716698701573194471827975012169318809) (391081338154695759658586236156015781640625) := rfl
  have hInt10 : (391081338154695759658586236156015781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782162676309391519317172472312031563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641851716698701573194471827975012169318809 : Int) * 1 * (782162676309391519317172472312031563281250 : Int) = (641851716698701573194471827975012169318809 : Int) * 391081338154695759658586236156015781640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P07LogArgument / pow2z q11EdgeS000G031082P07LogK) = N3.frac (641851716698701573194471827975012169318809) (782162676309391519317172472312031563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782162676309391519317172472312031563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902271927814 : Int) * 782162676309391519317172472312031563281250 ≤ (641851716698701573194471827975012169318809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 377014841098100272870627792543035703951284 rfl
  have hInt18 : (641851716698701573194471827975012169318809 : Int) * 1099511627776 < ((902271927814 : Int)+1) * 782162676309391519317172472312031563281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405147835211291246446544679768995859329965 rfl
  have hBridge19 : (rdn (q11EdgeS000G031082P07LogArgument / pow2z q11EdgeS000G031082P07LogK)) = N3.frac (902271927814) 1099511627776 := root129_rdn_cert (902271927814 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082P07LogDown = N3.frac (451135963907) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902271927814 : Int) * 549755813888 = (451135963907 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G031082P07LogArgument / pow2z q11EdgeS000G031082P07LogK)) = q11EdgeS000G031082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082P07LogUp_exact : rup (q11EdgeS000G031082P07LogArgument / pow2z q11EdgeS000G031082P07LogK) = q11EdgeS000G031082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G031082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G031082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P07LogArgument = N3.frac (641851716698701573194471827975012169318809) (391081338154695759658586236156015781640625) := rfl
  have hInt10 : (391081338154695759658586236156015781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782162676309391519317172472312031563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641851716698701573194471827975012169318809 : Int) * 1 * (782162676309391519317172472312031563281250 : Int) = (641851716698701573194471827975012169318809 : Int) * 391081338154695759658586236156015781640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P07LogArgument / pow2z q11EdgeS000G031082P07LogK) = N3.frac (641851716698701573194471827975012169318809) (782162676309391519317172472312031563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782162676309391519317172472312031563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902271927815 : Int)-1) * 782162676309391519317172472312031563281250 < (641851716698701573194471827975012169318809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377014841098100272870627792543035703951283 rfl
  have hInt18 : (641851716698701573194471827975012169318809 : Int) * 1099511627776 ≤ (902271927815 : Int) * 782162676309391519317172472312031563281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 405147835211291246446544679768995859329966 rfl
  have hBridge19 : (rup (q11EdgeS000G031082P07LogArgument / pow2z q11EdgeS000G031082P07LogK)) = N3.frac (902271927815) 1099511627776 := root129_rup_cert (902271927815 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082P07LogUp = N3.frac (902271927815) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902271927815 : Int) * 1099511627776 = (902271927815 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G031082P07LogArgument / pow2z q11EdgeS000G031082P07LogK)) = q11EdgeS000G031082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082P07LogY_exact : logCoordinate q11EdgeS000G031082P07LogDown = q11EdgeS000G031082P07LogY := by
  have hBridge1 : q11EdgeS000G031082P07LogDown = N3.frac (451135963907) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((451135963907 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-98619849981 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G031082P07LogDown - (1 : Rat)) = N3.frac (-98619849981) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((451135963907 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1000891777795 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G031082P07LogDown + (1 : Rat)) = N3.frac (1000891777795) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-98619849981 : Int) * 549755813888 * (1000891777795 : Int) = (-98619849981 : Int) * 549755813888 * (1000891777795 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G031082P07LogDown - (1 : Rat)) / (q11EdgeS000G031082P07LogDown + (1 : Rat))) = N3.frac (-98619849981) (1000891777795) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G031082P07LogDown = ((q11EdgeS000G031082P07LogDown - (1 : Rat)) / (q11EdgeS000G031082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G031082P07LogDown = N3.frac (-98619849981) (1000891777795) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G031082P07LogY = N3.frac (-98619849981) (1000891777795) := rfl
  have hInt23 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-98619849981 : Int) * 1000891777795 = (-98619849981 : Int) * 1000891777795 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G031082P07LogDown = q11EdgeS000G031082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G031082P07LogH0 : Rat := ((11134617588088139687013065313516562621111005361873811248841538785137389913470665844337975147352692904708017959728950154276 : Rat) / 11098490152538839253934795605236705067389539788273431686711194196865521978688450724787623569808934852808087308597763671875)
def q11EdgeS000G031082P07LogH1 : Rat := ((11143707765331331125642135195036155911341208964561799399660570918884543952882274287985764063374923 : Rat) / 33236165477242679236284237072797759911535751238395077675512253739061986791084407047309660387890625)
def q11EdgeS000G031082P07LogH2 : Rat := ((2227252590005808764340729295312485430249959564438415015267356852663597856 : Rat) / 11058988709758718749210467904697488102894031057378700786022551664953921875)
def q11EdgeS000G031082P07LogH3 : Rat := ((1589044518415728357562016981952083411770623221921 : Rat) / 11039290741855799007439896419962856008072568106875)
def q11EdgeS000G031082P07LogH4 : Rat := ((11107160732726466716985524 : Rat) / 99176650734905929851140475)
def q11EdgeS000G031082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082P07LogP1 : Rat := ((9725874810274945700361 : Rat) / 1001784350857635655062025)
def q11EdgeS000G031082P07LogP2 : Rat := ((94592640825140711022593310750967000795530321 : Rat) / 1003571885623254455221808765451168728006597100625)
def q11EdgeS000G031082P07LogP3 : Rat := ((919996182638621495920794455635812566497396642496840738265756145881 : Rat) / 1005362609978065340837315264063408009354002823398063707820231969541265625)
def q11EdgeS000G031082P07LogP4 : Rat := ((8947767698274077135065594807419544310566794165487550445435224597339057773682491630363041 : Rat) / 1007156529613414522311643547660538179137447007224093262894310719365514751244982031736656375390625)
def q11EdgeS000G031082P07LogP5 : Rat := ((87024868464835677540400935303980093467821411726198598360563233490198840372567947742348705712250897040434757801 : Rat) / 1008953650230803568539526873203336824308139980752130153337381290624138361698950065889783960891721350255280664417978515625)
def q11EdgeS000G031082P07LogP6 : Rat := ((846392976069635800388356362235545176830022071115785964116240661612894888105159108556091383686964621596604666569729729429523353266161 : Rat) / 1010753977541907527629966847815837312999104090138353737528241765938969854914576924637122531358393896191288348949513802175887449984499726806640625)
theorem q11EdgeS000G031082P07LogH6_exact : hsum (q11EdgeS000G031082P07LogY ^ 2) 6 0 = q11EdgeS000G031082P07LogH6 := by
  have hBridge1 : q11EdgeS000G031082P07LogY = N3.frac (-98619849981) (1000891777795) := rfl
  have hInt2 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98619849981 : Int) * (-98619849981 : Int) * (1001784350857635655062025 : Int) = (9725874810274945700361 : Int) * 1000891777795 * 1000891777795 := rfl
  have hBridge6 : (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) = N3.frac (9725874810274945700361) (1001784350857635655062025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P07LogY ^ 2) = (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) := pow_two q11EdgeS000G031082P07LogY
  have hBridge8 : (q11EdgeS000G031082P07LogY ^ 2) = N3.frac (9725874810274945700361) (1001784350857635655062025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G031082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G031082P07LogH5_exact : hsum (q11EdgeS000G031082P07LogY ^ 2) 5 1 = q11EdgeS000G031082P07LogH5 := by
  have hBridge1 : q11EdgeS000G031082P07LogY = N3.frac (-98619849981) (1000891777795) := rfl
  have hInt2 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98619849981 : Int) * (-98619849981 : Int) * (1001784350857635655062025 : Int) = (9725874810274945700361 : Int) * 1000891777795 * 1000891777795 := rfl
  have hBridge6 : (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) = N3.frac (9725874810274945700361) (1001784350857635655062025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P07LogY ^ 2) = (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) := pow_two q11EdgeS000G031082P07LogY
  have hBridge8 : (q11EdgeS000G031082P07LogY ^ 2) = N3.frac (9725874810274945700361) (1001784350857635655062025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9725874810274945700361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1001784350857635655062025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G031082P07LogY ^ 2) * q11EdgeS000G031082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082P07LogY ^ 2) * q11EdgeS000G031082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082P07LogY ^ 2) * q11EdgeS000G031082P07LogH6)) = q11EdgeS000G031082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P07LogY ^ 2) 5 0 q11EdgeS000G031082P07LogH6 q11EdgeS000G031082P07LogH5 q11EdgeS000G031082P07LogH6_exact hBridge32
theorem q11EdgeS000G031082P07LogH4_exact : hsum (q11EdgeS000G031082P07LogY ^ 2) 4 2 = q11EdgeS000G031082P07LogH4 := by
  have hBridge1 : q11EdgeS000G031082P07LogY = N3.frac (-98619849981) (1000891777795) := rfl
  have hInt2 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98619849981 : Int) * (-98619849981 : Int) * (1001784350857635655062025 : Int) = (9725874810274945700361 : Int) * 1000891777795 * 1000891777795 := rfl
  have hBridge6 : (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) = N3.frac (9725874810274945700361) (1001784350857635655062025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P07LogY ^ 2) = (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) := pow_two q11EdgeS000G031082P07LogY
  have hBridge8 : (q11EdgeS000G031082P07LogY ^ 2) = N3.frac (9725874810274945700361) (1001784350857635655062025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P07LogH4 = N3.frac (11107160732726466716985524) (99176650734905929851140475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11019627859433992205682275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9725874810274945700361 : Int) * (1 : Int) * (11019627859433992205682275 : Int) = (9725874810274945700361 : Int) * 1001784350857635655062025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G031082P07LogY ^ 2) * q11EdgeS000G031082P07LogH5) = N3.frac (9725874810274945700361) (11019627859433992205682275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11019627859433992205682275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99176650734905929851140475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11019627859433992205682275 + (9725874810274945700361 : Int) * 9) * (99176650734905929851140475 : Int) = (11107160732726466716985524 : Int) * 9 * 11019627859433992205682275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082P07LogY ^ 2) * q11EdgeS000G031082P07LogH5)) = N3.frac (11107160732726466716985524) (99176650734905929851140475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99176650734905929851140475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99176650734905929851140475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11107160732726466716985524 : Int) * 99176650734905929851140475 = (11107160732726466716985524 : Int) * 99176650734905929851140475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082P07LogY ^ 2) * q11EdgeS000G031082P07LogH5)) = q11EdgeS000G031082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P07LogY ^ 2) 4 1 q11EdgeS000G031082P07LogH5 q11EdgeS000G031082P07LogH4 q11EdgeS000G031082P07LogH5_exact hBridge32
theorem q11EdgeS000G031082P07LogH3_exact : hsum (q11EdgeS000G031082P07LogY ^ 2) 3 3 = q11EdgeS000G031082P07LogH3 := by
  have hBridge1 : q11EdgeS000G031082P07LogY = N3.frac (-98619849981) (1000891777795) := rfl
  have hInt2 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98619849981 : Int) * (-98619849981 : Int) * (1001784350857635655062025 : Int) = (9725874810274945700361 : Int) * 1000891777795 * 1000891777795 := rfl
  have hBridge6 : (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) = N3.frac (9725874810274945700361) (1001784350857635655062025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P07LogY ^ 2) = (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) := pow_two q11EdgeS000G031082P07LogY
  have hBridge8 : (q11EdgeS000G031082P07LogY ^ 2) = N3.frac (9725874810274945700361) (1001784350857635655062025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P07LogH3 = N3.frac (1589044518415728357562016981952083411770623221921) (11039290741855799007439896419962856008072568106875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P07LogH4 = N3.frac (11107160732726466716985524) (99176650734905929851140475) := rfl
  have hInt19 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99176650734905929851140475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11039290741855799007439896419962856008072568106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9725874810274945700361 : Int) * (11107160732726466716985524 : Int) * (11039290741855799007439896419962856008072568106875 : Int) = (12002983864899927927746064814532553474542063796 : Int) * 1001784350857635655062025 * 99176650734905929851140475 := rfl
  have hBridge23 : ((q11EdgeS000G031082P07LogY ^ 2) * q11EdgeS000G031082P07LogH4) = N3.frac (12002983864899927927746064814532553474542063796) (11039290741855799007439896419962856008072568106875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11039290741855799007439896419962856008072568106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11039290741855799007439896419962856008072568106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11039290741855799007439896419962856008072568106875 + (12002983864899927927746064814532553474542063796 : Int) * 7) * (11039290741855799007439896419962856008072568106875 : Int) = (1589044518415728357562016981952083411770623221921 : Int) * 7 * 11039290741855799007439896419962856008072568106875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082P07LogY ^ 2) * q11EdgeS000G031082P07LogH4)) = N3.frac (1589044518415728357562016981952083411770623221921) (11039290741855799007439896419962856008072568106875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11039290741855799007439896419962856008072568106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11039290741855799007439896419962856008072568106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1589044518415728357562016981952083411770623221921 : Int) * 11039290741855799007439896419962856008072568106875 = (1589044518415728357562016981952083411770623221921 : Int) * 11039290741855799007439896419962856008072568106875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082P07LogY ^ 2) * q11EdgeS000G031082P07LogH4)) = q11EdgeS000G031082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P07LogY ^ 2) 3 2 q11EdgeS000G031082P07LogH4 q11EdgeS000G031082P07LogH3 q11EdgeS000G031082P07LogH4_exact hBridge32
theorem q11EdgeS000G031082P07LogH2_exact : hsum (q11EdgeS000G031082P07LogY ^ 2) 2 4 = q11EdgeS000G031082P07LogH2 := by
  have hBridge1 : q11EdgeS000G031082P07LogY = N3.frac (-98619849981) (1000891777795) := rfl
  have hInt2 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98619849981 : Int) * (-98619849981 : Int) * (1001784350857635655062025 : Int) = (9725874810274945700361 : Int) * 1000891777795 * 1000891777795 := rfl
  have hBridge6 : (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) = N3.frac (9725874810274945700361) (1001784350857635655062025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P07LogY ^ 2) = (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) := pow_two q11EdgeS000G031082P07LogY
  have hBridge8 : (q11EdgeS000G031082P07LogY ^ 2) = N3.frac (9725874810274945700361) (1001784350857635655062025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P07LogH2 = N3.frac (2227252590005808764340729295312485430249959564438415015267356852663597856) (11058988709758718749210467904697488102894031057378700786022551664953921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P07LogH3 = N3.frac (1589044518415728357562016981952083411770623221921) (11039290741855799007439896419962856008072568106875) := rfl
  have hInt19 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11039290741855799007439896419962856008072568106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11058988709758718749210467904697488102894031057378700786022551664953921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9725874810274945700361 : Int) * (1589044518415728357562016981952083411770623221921 : Int) * (11058988709758718749210467904697488102894031057378700786022551664953921875 : Int) = (15454848054065014498635714372987809671153352962674858062846519672813481 : Int) * 1001784350857635655062025 * 11039290741855799007439896419962856008072568106875 := rfl
  have hBridge23 : ((q11EdgeS000G031082P07LogY ^ 2) * q11EdgeS000G031082P07LogH3) = N3.frac (15454848054065014498635714372987809671153352962674858062846519672813481) (11058988709758718749210467904697488102894031057378700786022551664953921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11058988709758718749210467904697488102894031057378700786022551664953921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11058988709758718749210467904697488102894031057378700786022551664953921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11058988709758718749210467904697488102894031057378700786022551664953921875 + (15454848054065014498635714372987809671153352962674858062846519672813481 : Int) * 5) * (11058988709758718749210467904697488102894031057378700786022551664953921875 : Int) = (2227252590005808764340729295312485430249959564438415015267356852663597856 : Int) * 5 * 11058988709758718749210467904697488102894031057378700786022551664953921875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082P07LogY ^ 2) * q11EdgeS000G031082P07LogH3)) = N3.frac (2227252590005808764340729295312485430249959564438415015267356852663597856) (11058988709758718749210467904697488102894031057378700786022551664953921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11058988709758718749210467904697488102894031057378700786022551664953921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11058988709758718749210467904697488102894031057378700786022551664953921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2227252590005808764340729295312485430249959564438415015267356852663597856 : Int) * 11058988709758718749210467904697488102894031057378700786022551664953921875 = (2227252590005808764340729295312485430249959564438415015267356852663597856 : Int) * 11058988709758718749210467904697488102894031057378700786022551664953921875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082P07LogY ^ 2) * q11EdgeS000G031082P07LogH3)) = q11EdgeS000G031082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P07LogY ^ 2) 2 3 q11EdgeS000G031082P07LogH3 q11EdgeS000G031082P07LogH2 q11EdgeS000G031082P07LogH3_exact hBridge32
theorem q11EdgeS000G031082P07LogH1_exact : hsum (q11EdgeS000G031082P07LogY ^ 2) 1 5 = q11EdgeS000G031082P07LogH1 := by
  have hBridge1 : q11EdgeS000G031082P07LogY = N3.frac (-98619849981) (1000891777795) := rfl
  have hInt2 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98619849981 : Int) * (-98619849981 : Int) * (1001784350857635655062025 : Int) = (9725874810274945700361 : Int) * 1000891777795 * 1000891777795 := rfl
  have hBridge6 : (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) = N3.frac (9725874810274945700361) (1001784350857635655062025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P07LogY ^ 2) = (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) := pow_two q11EdgeS000G031082P07LogY
  have hBridge8 : (q11EdgeS000G031082P07LogY ^ 2) = N3.frac (9725874810274945700361) (1001784350857635655062025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P07LogH1 = N3.frac (11143707765331331125642135195036155911341208964561799399660570918884543952882274287985764063374923) (33236165477242679236284237072797759911535751238395077675512253739061986791084407047309660387890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P07LogH2 = N3.frac (2227252590005808764340729295312485430249959564438415015267356852663597856) (11058988709758718749210467904697488102894031057378700786022551664953921875) := rfl
  have hInt19 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11058988709758718749210467904697488102894031057378700786022551664953921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11078721825747559745428079024265919970511917079465025891837417913020662263694802349103220129296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9725874810274945700361 : Int) * (2227252590005808764340729295312485430249959564438415015267356852663597856 : Int) * (11078721825747559745428079024265919970511917079465025891837417913020662263694802349103220129296875 : Int) = (21661979861257126738018723590078646943097295032257835941051001954627229729157312960847978026016 : Int) * 1001784350857635655062025 * 11058988709758718749210467904697488102894031057378700786022551664953921875 := rfl
  have hBridge23 : ((q11EdgeS000G031082P07LogY ^ 2) * q11EdgeS000G031082P07LogH2) = N3.frac (21661979861257126738018723590078646943097295032257835941051001954627229729157312960847978026016) (11078721825747559745428079024265919970511917079465025891837417913020662263694802349103220129296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11078721825747559745428079024265919970511917079465025891837417913020662263694802349103220129296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33236165477242679236284237072797759911535751238395077675512253739061986791084407047309660387890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11078721825747559745428079024265919970511917079465025891837417913020662263694802349103220129296875 + (21661979861257126738018723590078646943097295032257835941051001954627229729157312960847978026016 : Int) * 3) * (33236165477242679236284237072797759911535751238395077675512253739061986791084407047309660387890625 : Int) = (11143707765331331125642135195036155911341208964561799399660570918884543952882274287985764063374923 : Int) * 3 * 11078721825747559745428079024265919970511917079465025891837417913020662263694802349103220129296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082P07LogY ^ 2) * q11EdgeS000G031082P07LogH2)) = N3.frac (11143707765331331125642135195036155911341208964561799399660570918884543952882274287985764063374923) (33236165477242679236284237072797759911535751238395077675512253739061986791084407047309660387890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33236165477242679236284237072797759911535751238395077675512253739061986791084407047309660387890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33236165477242679236284237072797759911535751238395077675512253739061986791084407047309660387890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11143707765331331125642135195036155911341208964561799399660570918884543952882274287985764063374923 : Int) * 33236165477242679236284237072797759911535751238395077675512253739061986791084407047309660387890625 = (11143707765331331125642135195036155911341208964561799399660570918884543952882274287985764063374923 : Int) * 33236165477242679236284237072797759911535751238395077675512253739061986791084407047309660387890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082P07LogY ^ 2) * q11EdgeS000G031082P07LogH2)) = q11EdgeS000G031082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P07LogY ^ 2) 1 4 q11EdgeS000G031082P07LogH2 q11EdgeS000G031082P07LogH1 q11EdgeS000G031082P07LogH2_exact hBridge32
theorem q11EdgeS000G031082P07LogH0_exact : hsum (q11EdgeS000G031082P07LogY ^ 2) 0 6 = q11EdgeS000G031082P07LogH0 := by
  have hBridge1 : q11EdgeS000G031082P07LogY = N3.frac (-98619849981) (1000891777795) := rfl
  have hInt2 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98619849981 : Int) * (-98619849981 : Int) * (1001784350857635655062025 : Int) = (9725874810274945700361 : Int) * 1000891777795 * 1000891777795 := rfl
  have hBridge6 : (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) = N3.frac (9725874810274945700361) (1001784350857635655062025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P07LogY ^ 2) = (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) := pow_two q11EdgeS000G031082P07LogY
  have hBridge8 : (q11EdgeS000G031082P07LogY ^ 2) = N3.frac (9725874810274945700361) (1001784350857635655062025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P07LogH0 = N3.frac (11134617588088139687013065313516562621111005361873811248841538785137389913470665844337975147352692904708017959728950154276) (11098490152538839253934795605236705067389539788273431686711194196865521978688450724787623569808934852808087308597763671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P07LogH1 = N3.frac (11143707765331331125642135195036155911341208964561799399660570918884543952882274287985764063374923) (33236165477242679236284237072797759911535751238395077675512253739061986791084407047309660387890625) := rfl
  have hInt19 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33236165477242679236284237072797759911535751238395077675512253739061986791084407047309660387890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11098490152538839253934795605236705067389539788273431686711194196865521978688450724787623569808934852808087308597763671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9725874810274945700361 : Int) * (11143707765331331125642135195036155911341208964561799399660570918884543952882274287985764063374923 : Int) * (11098490152538839253934795605236705067389539788273431686711194196865521978688450724787623569808934852808087308597763671875 : Int) = (36127435549300433078269708279857553721465573600379562130344588271867934782215119550351577543758051899930651131186482401 : Int) * 1001784350857635655062025 * 33236165477242679236284237072797759911535751238395077675512253739061986791084407047309660387890625 := rfl
  have hBridge23 : ((q11EdgeS000G031082P07LogY ^ 2) * q11EdgeS000G031082P07LogH1) = N3.frac (36127435549300433078269708279857553721465573600379562130344588271867934782215119550351577543758051899930651131186482401) (11098490152538839253934795605236705067389539788273431686711194196865521978688450724787623569808934852808087308597763671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11098490152538839253934795605236705067389539788273431686711194196865521978688450724787623569808934852808087308597763671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11098490152538839253934795605236705067389539788273431686711194196865521978688450724787623569808934852808087308597763671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11098490152538839253934795605236705067389539788273431686711194196865521978688450724787623569808934852808087308597763671875 + (36127435549300433078269708279857553721465573600379562130344588271867934782215119550351577543758051899930651131186482401 : Int) * 1) * (11098490152538839253934795605236705067389539788273431686711194196865521978688450724787623569808934852808087308597763671875 : Int) = (11134617588088139687013065313516562621111005361873811248841538785137389913470665844337975147352692904708017959728950154276 : Int) * 1 * 11098490152538839253934795605236705067389539788273431686711194196865521978688450724787623569808934852808087308597763671875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082P07LogY ^ 2) * q11EdgeS000G031082P07LogH1)) = N3.frac (11134617588088139687013065313516562621111005361873811248841538785137389913470665844337975147352692904708017959728950154276) (11098490152538839253934795605236705067389539788273431686711194196865521978688450724787623569808934852808087308597763671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11098490152538839253934795605236705067389539788273431686711194196865521978688450724787623569808934852808087308597763671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11098490152538839253934795605236705067389539788273431686711194196865521978688450724787623569808934852808087308597763671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11134617588088139687013065313516562621111005361873811248841538785137389913470665844337975147352692904708017959728950154276 : Int) * 11098490152538839253934795605236705067389539788273431686711194196865521978688450724787623569808934852808087308597763671875 = (11134617588088139687013065313516562621111005361873811248841538785137389913470665844337975147352692904708017959728950154276 : Int) * 11098490152538839253934795605236705067389539788273431686711194196865521978688450724787623569808934852808087308597763671875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082P07LogY ^ 2) * q11EdgeS000G031082P07LogH1)) = q11EdgeS000G031082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P07LogY ^ 2) 0 5 q11EdgeS000G031082P07LogH1 q11EdgeS000G031082P07LogH0 q11EdgeS000G031082P07LogH1_exact hBridge32
theorem q11EdgeS000G031082P07LogP0_exact : (q11EdgeS000G031082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G031082P07LogP0 := by
  have hBridge1 : q11EdgeS000G031082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G031082P07LogP1_exact : (q11EdgeS000G031082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G031082P07LogP1 := by
  have hBridge1 : q11EdgeS000G031082P07LogP1 = N3.frac (9725874810274945700361) (1001784350857635655062025) := rfl
  have hBridge2 : q11EdgeS000G031082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082P07LogY = N3.frac (-98619849981) (1000891777795) := rfl
  have hInt4 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98619849981 : Int) * (-98619849981 : Int) * (1001784350857635655062025 : Int) = (9725874810274945700361 : Int) * 1000891777795 * 1000891777795 := rfl
  have hBridge8 : (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) = N3.frac (9725874810274945700361) (1001784350857635655062025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P07LogY ^ 2) = (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) := pow_two q11EdgeS000G031082P07LogY
  have hBridge10 : (q11EdgeS000G031082P07LogY ^ 2) = N3.frac (9725874810274945700361) (1001784350857635655062025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9725874810274945700361 : Int) * (1001784350857635655062025 : Int) = (9725874810274945700361 : Int) * 1 * 1001784350857635655062025 := rfl
  have hBridge15 : (q11EdgeS000G031082P07LogP0 * (q11EdgeS000G031082P07LogY ^ 2)) = N3.frac (9725874810274945700361) (1001784350857635655062025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9725874810274945700361 : Int) * 1001784350857635655062025 = (9725874810274945700361 : Int) * 1001784350857635655062025 := rfl
  have hBridge19 : (q11EdgeS000G031082P07LogP0 * (q11EdgeS000G031082P07LogY ^ 2)) = q11EdgeS000G031082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P07LogY ^ 2) 0 q11EdgeS000G031082P07LogP0 q11EdgeS000G031082P07LogP1 q11EdgeS000G031082P07LogP0_exact hBridge19
theorem q11EdgeS000G031082P07LogP2_exact : (q11EdgeS000G031082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G031082P07LogP2 := by
  have hBridge1 : q11EdgeS000G031082P07LogP2 = N3.frac (94592640825140711022593310750967000795530321) (1003571885623254455221808765451168728006597100625) := rfl
  have hBridge2 : q11EdgeS000G031082P07LogP1 = N3.frac (9725874810274945700361) (1001784350857635655062025) := rfl
  have hBridge3 : q11EdgeS000G031082P07LogY = N3.frac (-98619849981) (1000891777795) := rfl
  have hInt4 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98619849981 : Int) * (-98619849981 : Int) * (1001784350857635655062025 : Int) = (9725874810274945700361 : Int) * 1000891777795 * 1000891777795 := rfl
  have hBridge8 : (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) = N3.frac (9725874810274945700361) (1001784350857635655062025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P07LogY ^ 2) = (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) := pow_two q11EdgeS000G031082P07LogY
  have hBridge10 : (q11EdgeS000G031082P07LogY ^ 2) = N3.frac (9725874810274945700361) (1001784350857635655062025) := hBridge9.trans hBridge8
  have hInt11 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1003571885623254455221808765451168728006597100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9725874810274945700361 : Int) * (9725874810274945700361 : Int) * (1003571885623254455221808765451168728006597100625 : Int) = (94592640825140711022593310750967000795530321 : Int) * 1001784350857635655062025 * 1001784350857635655062025 := rfl
  have hBridge15 : (q11EdgeS000G031082P07LogP1 * (q11EdgeS000G031082P07LogY ^ 2)) = N3.frac (94592640825140711022593310750967000795530321) (1003571885623254455221808765451168728006597100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1003571885623254455221808765451168728006597100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1003571885623254455221808765451168728006597100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94592640825140711022593310750967000795530321 : Int) * 1003571885623254455221808765451168728006597100625 = (94592640825140711022593310750967000795530321 : Int) * 1003571885623254455221808765451168728006597100625 := rfl
  have hBridge19 : (q11EdgeS000G031082P07LogP1 * (q11EdgeS000G031082P07LogY ^ 2)) = q11EdgeS000G031082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P07LogY ^ 2) 1 q11EdgeS000G031082P07LogP1 q11EdgeS000G031082P07LogP2 q11EdgeS000G031082P07LogP1_exact hBridge19
theorem q11EdgeS000G031082P07LogP3_exact : (q11EdgeS000G031082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G031082P07LogP3 := by
  have hBridge1 : q11EdgeS000G031082P07LogP3 = N3.frac (919996182638621495920794455635812566497396642496840738265756145881) (1005362609978065340837315264063408009354002823398063707820231969541265625) := rfl
  have hBridge2 : q11EdgeS000G031082P07LogP2 = N3.frac (94592640825140711022593310750967000795530321) (1003571885623254455221808765451168728006597100625) := rfl
  have hBridge3 : q11EdgeS000G031082P07LogY = N3.frac (-98619849981) (1000891777795) := rfl
  have hInt4 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98619849981 : Int) * (-98619849981 : Int) * (1001784350857635655062025 : Int) = (9725874810274945700361 : Int) * 1000891777795 * 1000891777795 := rfl
  have hBridge8 : (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) = N3.frac (9725874810274945700361) (1001784350857635655062025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P07LogY ^ 2) = (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) := pow_two q11EdgeS000G031082P07LogY
  have hBridge10 : (q11EdgeS000G031082P07LogY ^ 2) = N3.frac (9725874810274945700361) (1001784350857635655062025) := hBridge9.trans hBridge8
  have hInt11 : (1003571885623254455221808765451168728006597100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1005362609978065340837315264063408009354002823398063707820231969541265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94592640825140711022593310750967000795530321 : Int) * (9725874810274945700361 : Int) * (1005362609978065340837315264063408009354002823398063707820231969541265625 : Int) = (919996182638621495920794455635812566497396642496840738265756145881 : Int) * 1003571885623254455221808765451168728006597100625 * 1001784350857635655062025 := rfl
  have hBridge15 : (q11EdgeS000G031082P07LogP2 * (q11EdgeS000G031082P07LogY ^ 2)) = N3.frac (919996182638621495920794455635812566497396642496840738265756145881) (1005362609978065340837315264063408009354002823398063707820231969541265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1005362609978065340837315264063408009354002823398063707820231969541265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1005362609978065340837315264063408009354002823398063707820231969541265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (919996182638621495920794455635812566497396642496840738265756145881 : Int) * 1005362609978065340837315264063408009354002823398063707820231969541265625 = (919996182638621495920794455635812566497396642496840738265756145881 : Int) * 1005362609978065340837315264063408009354002823398063707820231969541265625 := rfl
  have hBridge19 : (q11EdgeS000G031082P07LogP2 * (q11EdgeS000G031082P07LogY ^ 2)) = q11EdgeS000G031082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P07LogY ^ 2) 2 q11EdgeS000G031082P07LogP2 q11EdgeS000G031082P07LogP3 q11EdgeS000G031082P07LogP2_exact hBridge19
theorem q11EdgeS000G031082P07LogP4_exact : (q11EdgeS000G031082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G031082P07LogP4 := by
  have hBridge1 : q11EdgeS000G031082P07LogP4 = N3.frac (8947767698274077135065594807419544310566794165487550445435224597339057773682491630363041) (1007156529613414522311643547660538179137447007224093262894310719365514751244982031736656375390625) := rfl
  have hBridge2 : q11EdgeS000G031082P07LogP3 = N3.frac (919996182638621495920794455635812566497396642496840738265756145881) (1005362609978065340837315264063408009354002823398063707820231969541265625) := rfl
  have hBridge3 : q11EdgeS000G031082P07LogY = N3.frac (-98619849981) (1000891777795) := rfl
  have hInt4 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98619849981 : Int) * (-98619849981 : Int) * (1001784350857635655062025 : Int) = (9725874810274945700361 : Int) * 1000891777795 * 1000891777795 := rfl
  have hBridge8 : (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) = N3.frac (9725874810274945700361) (1001784350857635655062025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P07LogY ^ 2) = (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) := pow_two q11EdgeS000G031082P07LogY
  have hBridge10 : (q11EdgeS000G031082P07LogY ^ 2) = N3.frac (9725874810274945700361) (1001784350857635655062025) := hBridge9.trans hBridge8
  have hInt11 : (1005362609978065340837315264063408009354002823398063707820231969541265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1007156529613414522311643547660538179137447007224093262894310719365514751244982031736656375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (919996182638621495920794455635812566497396642496840738265756145881 : Int) * (9725874810274945700361 : Int) * (1007156529613414522311643547660538179137447007224093262894310719365514751244982031736656375390625 : Int) = (8947767698274077135065594807419544310566794165487550445435224597339057773682491630363041 : Int) * 1005362609978065340837315264063408009354002823398063707820231969541265625 * 1001784350857635655062025 := rfl
  have hBridge15 : (q11EdgeS000G031082P07LogP3 * (q11EdgeS000G031082P07LogY ^ 2)) = N3.frac (8947767698274077135065594807419544310566794165487550445435224597339057773682491630363041) (1007156529613414522311643547660538179137447007224093262894310719365514751244982031736656375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1007156529613414522311643547660538179137447007224093262894310719365514751244982031736656375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1007156529613414522311643547660538179137447007224093262894310719365514751244982031736656375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8947767698274077135065594807419544310566794165487550445435224597339057773682491630363041 : Int) * 1007156529613414522311643547660538179137447007224093262894310719365514751244982031736656375390625 = (8947767698274077135065594807419544310566794165487550445435224597339057773682491630363041 : Int) * 1007156529613414522311643547660538179137447007224093262894310719365514751244982031736656375390625 := rfl
  have hBridge19 : (q11EdgeS000G031082P07LogP3 * (q11EdgeS000G031082P07LogY ^ 2)) = q11EdgeS000G031082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P07LogY ^ 2) 3 q11EdgeS000G031082P07LogP3 q11EdgeS000G031082P07LogP4 q11EdgeS000G031082P07LogP3_exact hBridge19
theorem q11EdgeS000G031082P07LogP5_exact : (q11EdgeS000G031082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G031082P07LogP5 := by
  have hBridge1 : q11EdgeS000G031082P07LogP5 = N3.frac (87024868464835677540400935303980093467821411726198598360563233490198840372567947742348705712250897040434757801) (1008953650230803568539526873203336824308139980752130153337381290624138361698950065889783960891721350255280664417978515625) := rfl
  have hBridge2 : q11EdgeS000G031082P07LogP4 = N3.frac (8947767698274077135065594807419544310566794165487550445435224597339057773682491630363041) (1007156529613414522311643547660538179137447007224093262894310719365514751244982031736656375390625) := rfl
  have hBridge3 : q11EdgeS000G031082P07LogY = N3.frac (-98619849981) (1000891777795) := rfl
  have hInt4 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98619849981 : Int) * (-98619849981 : Int) * (1001784350857635655062025 : Int) = (9725874810274945700361 : Int) * 1000891777795 * 1000891777795 := rfl
  have hBridge8 : (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) = N3.frac (9725874810274945700361) (1001784350857635655062025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P07LogY ^ 2) = (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) := pow_two q11EdgeS000G031082P07LogY
  have hBridge10 : (q11EdgeS000G031082P07LogY ^ 2) = N3.frac (9725874810274945700361) (1001784350857635655062025) := hBridge9.trans hBridge8
  have hInt11 : (1007156529613414522311643547660538179137447007224093262894310719365514751244982031736656375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1008953650230803568539526873203336824308139980752130153337381290624138361698950065889783960891721350255280664417978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8947767698274077135065594807419544310566794165487550445435224597339057773682491630363041 : Int) * (9725874810274945700361 : Int) * (1008953650230803568539526873203336824308139980752130153337381290624138361698950065889783960891721350255280664417978515625 : Int) = (87024868464835677540400935303980093467821411726198598360563233490198840372567947742348705712250897040434757801 : Int) * 1007156529613414522311643547660538179137447007224093262894310719365514751244982031736656375390625 * 1001784350857635655062025 := rfl
  have hBridge15 : (q11EdgeS000G031082P07LogP4 * (q11EdgeS000G031082P07LogY ^ 2)) = N3.frac (87024868464835677540400935303980093467821411726198598360563233490198840372567947742348705712250897040434757801) (1008953650230803568539526873203336824308139980752130153337381290624138361698950065889783960891721350255280664417978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1008953650230803568539526873203336824308139980752130153337381290624138361698950065889783960891721350255280664417978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1008953650230803568539526873203336824308139980752130153337381290624138361698950065889783960891721350255280664417978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87024868464835677540400935303980093467821411726198598360563233490198840372567947742348705712250897040434757801 : Int) * 1008953650230803568539526873203336824308139980752130153337381290624138361698950065889783960891721350255280664417978515625 = (87024868464835677540400935303980093467821411726198598360563233490198840372567947742348705712250897040434757801 : Int) * 1008953650230803568539526873203336824308139980752130153337381290624138361698950065889783960891721350255280664417978515625 := rfl
  have hBridge19 : (q11EdgeS000G031082P07LogP4 * (q11EdgeS000G031082P07LogY ^ 2)) = q11EdgeS000G031082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P07LogY ^ 2) 4 q11EdgeS000G031082P07LogP4 q11EdgeS000G031082P07LogP5 q11EdgeS000G031082P07LogP4_exact hBridge19
theorem q11EdgeS000G031082P07LogP6_exact : (q11EdgeS000G031082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G031082P07LogP6 := by
  have hBridge1 : q11EdgeS000G031082P07LogP6 = N3.frac (846392976069635800388356362235545176830022071115785964116240661612894888105159108556091383686964621596604666569729729429523353266161) (1010753977541907527629966847815837312999104090138353737528241765938969854914576924637122531358393896191288348949513802175887449984499726806640625) := rfl
  have hBridge2 : q11EdgeS000G031082P07LogP5 = N3.frac (87024868464835677540400935303980093467821411726198598360563233490198840372567947742348705712250897040434757801) (1008953650230803568539526873203336824308139980752130153337381290624138361698950065889783960891721350255280664417978515625) := rfl
  have hBridge3 : q11EdgeS000G031082P07LogY = N3.frac (-98619849981) (1000891777795) := rfl
  have hInt4 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98619849981 : Int) * (-98619849981 : Int) * (1001784350857635655062025 : Int) = (9725874810274945700361 : Int) * 1000891777795 * 1000891777795 := rfl
  have hBridge8 : (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) = N3.frac (9725874810274945700361) (1001784350857635655062025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P07LogY ^ 2) = (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) := pow_two q11EdgeS000G031082P07LogY
  have hBridge10 : (q11EdgeS000G031082P07LogY ^ 2) = N3.frac (9725874810274945700361) (1001784350857635655062025) := hBridge9.trans hBridge8
  have hInt11 : (1008953650230803568539526873203336824308139980752130153337381290624138361698950065889783960891721350255280664417978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1010753977541907527629966847815837312999104090138353737528241765938969854914576924637122531358393896191288348949513802175887449984499726806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87024868464835677540400935303980093467821411726198598360563233490198840372567947742348705712250897040434757801 : Int) * (9725874810274945700361 : Int) * (1010753977541907527629966847815837312999104090138353737528241765938969854914576924637122531358393896191288348949513802175887449984499726806640625 : Int) = (846392976069635800388356362235545176830022071115785964116240661612894888105159108556091383686964621596604666569729729429523353266161 : Int) * 1008953650230803568539526873203336824308139980752130153337381290624138361698950065889783960891721350255280664417978515625 * 1001784350857635655062025 := rfl
  have hBridge15 : (q11EdgeS000G031082P07LogP5 * (q11EdgeS000G031082P07LogY ^ 2)) = N3.frac (846392976069635800388356362235545176830022071115785964116240661612894888105159108556091383686964621596604666569729729429523353266161) (1010753977541907527629966847815837312999104090138353737528241765938969854914576924637122531358393896191288348949513802175887449984499726806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1010753977541907527629966847815837312999104090138353737528241765938969854914576924637122531358393896191288348949513802175887449984499726806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1010753977541907527629966847815837312999104090138353737528241765938969854914576924637122531358393896191288348949513802175887449984499726806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (846392976069635800388356362235545176830022071115785964116240661612894888105159108556091383686964621596604666569729729429523353266161 : Int) * 1010753977541907527629966847815837312999104090138353737528241765938969854914576924637122531358393896191288348949513802175887449984499726806640625 = (846392976069635800388356362235545176830022071115785964116240661612894888105159108556091383686964621596604666569729729429523353266161 : Int) * 1010753977541907527629966847815837312999104090138353737528241765938969854914576924637122531358393896191288348949513802175887449984499726806640625 := rfl
  have hBridge19 : (q11EdgeS000G031082P07LogP5 * (q11EdgeS000G031082P07LogY ^ 2)) = q11EdgeS000G031082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P07LogY ^ 2) 5 q11EdgeS000G031082P07LogP5 q11EdgeS000G031082P07LogP6 q11EdgeS000G031082P07LogP5_exact hBridge19
def q11EdgeS000G031082P07LogPositive : QI := ⟨((544743956011 : Rat) / 1099511627776), ((544743956013 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G031082P07LogPositive_exact : logPos q11EdgeS000G031082P07LogArgument q11EdgeS000G031082P07LogK = q11EdgeS000G031082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G031082P07LogArgument q11EdgeS000G031082P07LogK q11EdgeS000G031082P07LogDown q11EdgeS000G031082P07LogUp q11EdgeS000G031082P07LogY q11EdgeS000G031082P07LogH0 q11EdgeS000G031082P07LogP6 q11EdgeS000G031082P07LogPositive
    q11EdgeS000G031082P07LogDown_exact q11EdgeS000G031082P07LogUp_exact q11EdgeS000G031082P07LogY_exact q11EdgeS000G031082P07LogH0_exact q11EdgeS000G031082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P07LogDown = N3.frac (451135963907) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G031082P07LogUp = N3.frac (902271927815) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G031082P07LogY = N3.frac (-98619849981) (1000891777795) := rfl
  have hBridge7 : q11EdgeS000G031082P07LogH0 = N3.frac (11134617588088139687013065313516562621111005361873811248841538785137389913470665844337975147352692904708017959728950154276) (11098490152538839253934795605236705067389539788273431686711194196865521978688450724787623569808934852808087308597763671875) := rfl
  have hBridge8 : q11EdgeS000G031082P07LogP6 = N3.frac (846392976069635800388356362235545176830022071115785964116240661612894888105159108556091383686964621596604666569729729429523353266161) (1010753977541907527629966847815837312999104090138353737528241765938969854914576924637122531358393896191288348949513802175887449984499726806640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (451135963907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451135963906 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G031082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1000891777795 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000891777794 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-98619849981 : Int) * 1 < (0 : Int) * 1000891777795 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98619849980 rfl
  have hBridge16 : q11EdgeS000G031082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G031082P07LogY) = N3.frac (98619849981) (1000891777795) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-98619849981) (1000891777795))
  have hInt18 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11098490152538839253934795605236705067389539788273431686711194196865521978688450724787623569808934852808087308597763671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11108387539614899553656529022335318746687601758471882934477852636428219509790129548366940828599309093302423154255992470104235791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-98619849981 : Int) * (11134617588088139687013065313516562621111005361873811248841538785137389913470665844337975147352692904708017959728950154276 : Int) * (11108387539614899553656529022335318746687601758471882934477852636428219509790129548366940828599309093302423154255992470104235791015625 : Int) = (-1098094316133056388538600795205958137252759492336081882413462815031442385740379636612791807293228943558667859796322763637325925668756 : Int) * 1000891777795 * 11098490152538839253934795605236705067389539788273431686711194196865521978688450724787623569808934852808087308597763671875 := rfl
  have hBridge22 : (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogH0) = N3.frac (-1098094316133056388538600795205958137252759492336081882413462815031442385740379636612791807293228943558667859796322763637325925668756) (11108387539614899553656529022335318746687601758471882934477852636428219509790129548366940828599309093302423154255992470104235791015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11108387539614899553656529022335318746687601758471882934477852636428219509790129548366940828599309093302423154255992470104235791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11108387539614899553656529022335318746687601758471882934477852636428219509790129548366940828599309093302423154255992470104235791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1098094316133056388538600795205958137252759492336081882413462815031442385740379636612791807293228943558667859796322763637325925668756 : Int) * (11108387539614899553656529022335318746687601758471882934477852636428219509790129548366940828599309093302423154255992470104235791015625 : Int) = (-2196188632266112777077201590411916274505518984672163764826925630062884771480759273225583614586457887117335719592645527274651851337512 : Int) * 1 * 11108387539614899553656529022335318746687601758471882934477852636428219509790129548366940828599309093302423154255992470104235791015625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogH0)) = N3.frac (-2196188632266112777077201590411916274505518984672163764826925630062884771480759273225583614586457887117335719592645527274651851337512) (11108387539614899553656529022335318746687601758471882934477852636428219509790129548366940828599309093302423154255992470104235791015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1010753977541907527629966847815837312999104090138353737528241765938969854914576924637122531358393896191288348949513802175887449984499726806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1011655345495287329445050601227305620964169156020832799869224710131225815556364115960333305664553503054775274971549190160713929096815076757190353367919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98619849981 : Int) * (846392976069635800388356362235545176830022071115785964116240661612894888105159108556091383686964621596604666569729729429523353266161 : Int) * (1011655345495287329445050601227305620964169156020832799869224710131225815556364115960333305664553503054775274971549190160713929096815076757190353367919921875 : Int) = (83471148324959605643606565982836359124724893790357725062049103293955879360052572637937425782935161647111584916071271792055313811444864183792941 : Int) * 1000891777795 * 1010753977541907527629966847815837312999104090138353737528241765938969854914576924637122531358393896191288348949513802175887449984499726806640625 := rfl
  have hBridge32 : ((-q11EdgeS000G031082P07LogY) * q11EdgeS000G031082P07LogP6) = N3.frac (83471148324959605643606565982836359124724893790357725062049103293955879360052572637937425782935161647111584916071271792055313811444864183792941) (1011655345495287329445050601227305620964169156020832799869224710131225815556364115960333305664553503054775274971549190160713929096815076757190353367919921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1000891777795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-98619849981 : Int) * (-98619849981 : Int) * (1001784350857635655062025 : Int) = (9725874810274945700361 : Int) * 1000891777795 * 1000891777795 := rfl
  have hBridge37 : (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) = N3.frac (9725874810274945700361) (1001784350857635655062025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G031082P07LogY ^ 2) = (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogY) := pow_two q11EdgeS000G031082P07LogY
  have hBridge39 : (q11EdgeS000G031082P07LogY ^ 2) = N3.frac (9725874810274945700361) (1001784350857635655062025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1001784350857635655062025 - (9725874810274945700361 : Int) * 1) * (1001784350857635655062025 : Int) = (992058476047360709361664 : Int) * 1 * 1001784350857635655062025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G031082P07LogY ^ 2)) = N3.frac (992058476047360709361664) (1001784350857635655062025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1011655345495287329445050601227305620964169156020832799869224710131225815556364115960333305664553503054775274971549190160713929096815076757190353367919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1001784350857635655062025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1001833637626713453803091591845453278723967699320230292074673297905946204140874618098904014963968483321694160447436658152981041683932054669177651200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (992058476047360709361664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (83471148324959605643606565982836359124724893790357725062049103293955879360052572637937425782935161647111584916071271792055313811444864183792941 : Int) * 1001784350857635655062025 * (1001833637626713453803091591845453278723967699320230292074673297905946204140874618098904014963968483321694160447436658152981041683932054669177651200000000000 : Int) = (83471148324959605643606565982836359124724893790357725062049103293955879360052572637937425782935161647111584916071271792055313811444864183792941 : Int) * 1011655345495287329445050601227305620964169156020832799869224710131225815556364115960333305664553503054775274971549190160713929096815076757190353367919921875 * (992058476047360709361664 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G031082P07LogY) * q11EdgeS000G031082P07LogP6) / ((1 : Rat) - (q11EdgeS000G031082P07LogY ^ 2))) = N3.frac (83471148324959605643606565982836359124724893790357725062049103293955879360052572637937425782935161647111584916071271792055313811444864183792941) (1001833637626713453803091591845453278723967699320230292074673297905946204140874618098904014963968483321694160447436658152981041683932054669177651200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1001833637626713453803091591845453278723967699320230292074673297905946204140874618098904014963968483321694160447436658152981041683932054669177651200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (500916818813356726901545795922726639361983849660115146037336648952973102070437309049452007481984241660847080223718329076490520841966027334588825600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (83471148324959605643606565982836359124724893790357725062049103293955879360052572637937425782935161647111584916071271792055313811444864183792941 : Int) * (500916818813356726901545795922726639361983849660115146037336648952973102070437309049452007481984241660847080223718329076490520841966027334588825600000000000 : Int) = (83471148324959605643606565982836359124724893790357725062049103293955879360052572637937425782935161647111584916071271792055313811444864183792941 : Int) * 1 * 1001833637626713453803091591845453278723967699320230292074673297905946204140874618098904014963968483321694160447436658152981041683932054669177651200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G031082P07LogY) * q11EdgeS000G031082P07LogP6) / ((1 : Rat) - (q11EdgeS000G031082P07LogY ^ 2)))) = N3.frac (83471148324959605643606565982836359124724893790357725062049103293955879360052572637937425782935161647111584916071271792055313811444864183792941) (500916818813356726901545795922726639361983849660115146037336648952973102070437309049452007481984241660847080223718329076490520841966027334588825600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G031082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G031082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G031082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G031082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((902271927815 : Int) * 549755813888 - (451135963907 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G031082P07LogUp - q11EdgeS000G031082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902271927814 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (451135963907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (902271927814 : Int) = (1 : Int) * 1099511627776 * (451135963907 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G031082P07LogUp - q11EdgeS000G031082P07LogDown) / q11EdgeS000G031082P07LogDown) = N3.frac (1) (902271927814) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11108387539614899553656529022335318746687601758471882934477852636428219509790129548366940828599309093302423154255992470104235791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (500916818813356726901545795922726639361983849660115146037336648952973102070437309049452007481984241660847080223718329076490520841966027334588825600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1102017001389384799183400751029998606596364469252253321282140627696540824554962079908794416460365331653863576492180323968279145852325260136095416320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2196188632266112777077201590411916274505518984672163764826925630062884771480759273225583614586457887117335719592645527274651851337512 : Int) * 500916818813356726901545795922726639361983849660115146037336648952973102070437309049452007481984241660847080223718329076490520841966027334588825600000000000 - (83471148324959605643606565982836359124724893790357725062049103293955879360052572637937425782935161647111584916071271792055313811444864183792941 : Int) * 11108387539614899553656529022335318746687601758471882934477852636428219509790129548366940828599309093302423154255992470104235791015625) * (1102017001389384799183400751029998606596364469252253321282140627696540824554962079908794416460365331653863576492180323968279145852325260136095416320000000000 : Int) = (-217874754764029368485063119874920784244385021022763338284980794081567622680369250569865613852635308381648354043399540862179810609605683463933064079018138467 : Int) * 11108387539614899553656529022335318746687601758471882934477852636428219509790129548366940828599309093302423154255992470104235791015625 * 500916818813356726901545795922726639361983849660115146037336648952973102070437309049452007481984241660847080223718329076490520841966027334588825600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P07LogY) * q11EdgeS000G031082P07LogP6) / ((1 : Rat) - (q11EdgeS000G031082P07LogY ^ 2))))) = N3.frac (-217874754764029368485063119874920784244385021022763338284980794081567622680369250569865613852635308381648354043399540862179810609605683463933064079018138467) (1102017001389384799183400751029998606596364469252253321282140627696540824554962079908794416460365331653863576492180323968279145852325260136095416320000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G031082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1102017001389384799183400751029998606596364469252253321282140627696540824554962079908794416460365331653863576492180323968279145852325260136095416320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (53809423895966054647626989796386650712713108850207681703229522836745157448972757808046602366228775959661307445907242381263630168570569342582784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-217874754764029368485063119874920784244385021022763338284980794081567622680369250569865613852635308381648354043399540862179810609605683463933064079018138467 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1102017001389384799183400751029998606596364469252253321282140627696540824554962079908794416460365331653863576492180323968279145852325260136095416320000000000) * (53809423895966054647626989796386650712713108850207681703229522836745157448972757808046602366228775959661307445907242381263630168570569342582784000000000000000000000 : Int) = (26659434701081447159646045106905790419317244155825826170416354247046566921212090923430197571965052328531891780109961300309543348443341536107257320798183718483292553 : Int) * 1102017001389384799183400751029998606596364469252253321282140627696540824554962079908794416460365331653863576492180323968279145852325260136095416320000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P07LogY) * q11EdgeS000G031082P07LogP6) / ((1 : Rat) - (q11EdgeS000G031082P07LogY ^ 2))))) + ((q11EdgeS000G031082P07LogK : Rat) * L2.lo)) = N3.frac (26659434701081447159646045106905790419317244155825826170416354247046566921212090923430197571965052328531891780109961300309543348443341536107257320798183718483292553) (53809423895966054647626989796386650712713108850207681703229522836745157448972757808046602366228775959661307445907242381263630168570569342582784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11108387539614899553656529022335318746687601758471882934477852636428219509790129548366940828599309093302423154255992470104235791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (500916818813356726901545795922726639361983849660115146037336648952973102070437309049452007481984241660847080223718329076490520841966027334588825600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5510085006946923995917003755149993032981822346261266606410703138482704122774810399543972082301826658269317882460901619841395729261626300680477081600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2196188632266112777077201590411916274505518984672163764826925630062884771480759273225583614586457887117335719592645527274651851337512 : Int) * 500916818813356726901545795922726639361983849660115146037336648952973102070437309049452007481984241660847080223718329076490520841966027334588825600000000000 + (83471148324959605643606565982836359124724893790357725062049103293955879360052572637937425782935161647111584916071271792055313811444864183792941 : Int) * 11108387539614899553656529022335318746687601758471882934477852636428219509790129548366940828599309093302423154255992470104235791015625) * (5510085006946923995917003755149993032981822346261266606410703138482704122774810399543972082301826658269317882460901619841395729261626300680477081600000000000 : Int) = (-1089373773818310477162166488050444576770302705213072743761516100456473033129379223503406912665141918541017196660761249442745485068603200415813533383047247633 : Int) * 11108387539614899553656529022335318746687601758471882934477852636428219509790129548366940828599309093302423154255992470104235791015625 * 500916818813356726901545795922726639361983849660115146037336648952973102070437309049452007481984241660847080223718329076490520841966027334588825600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P07LogY) * q11EdgeS000G031082P07LogP6) / ((1 : Rat) - (q11EdgeS000G031082P07LogY ^ 2))))) = N3.frac (-1089373773818310477162166488050444576770302705213072743761516100456473033129379223503406912665141918541017196660761249442745485068603200415813533383047247633) (5510085006946923995917003755149993032981822346261266606410703138482704122774810399543972082301826658269317882460901619841395729261626300680477081600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5510085006946923995917003755149993032981822346261266606410703138482704122774810399543972082301826658269317882460901619841395729261626300680477081600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902271927814 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5510085006946923995917003755149993032981822346261266606410703138482704122774810399543972082301826658269317882460901619841395729261626300680477081600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1089373773818310477162166488050444576770302705213072743761516100456473033129379223503406912665141918541017196660761249442745485068603200415813533383047247633 : Int) * 902271927814 + (1 : Int) * 5510085006946923995917003755149993032981822346261266606410703138482704122774810399543972082301826658269317882460901619841395729261626300680477081600000000000) * (5510085006946923995917003755149993032981822346261266606410703138482704122774810399543972082301826658269317882460901619841395729261626300680477081600000000000 : Int) = (-1089373773812203576529342181104232763731223659125039597152708570454665303476929101129511519611210493124517846383138296471854905757099846760327478983047247633 : Int) * 5510085006946923995917003755149993032981822346261266606410703138482704122774810399543972082301826658269317882460901619841395729261626300680477081600000000000 * 902271927814 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P07LogY) * q11EdgeS000G031082P07LogP6) / ((1 : Rat) - (q11EdgeS000G031082P07LogY ^ 2))))) + ((q11EdgeS000G031082P07LogUp - q11EdgeS000G031082P07LogDown) / q11EdgeS000G031082P07LogDown)) = N3.frac (-1089373773812203576529342181104232763731223659125039597152708570454665303476929101129511519611210493124517846383138296471854905757099846760327478983047247633) (5510085006946923995917003755149993032981822346261266606410703138482704122774810399543972082301826658269317882460901619841395729261626300680477081600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G031082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5510085006946923995917003755149993032981822346261266606410703138482704122774810399543972082301826658269317882460901619841395729261626300680477081600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (53809423895966054647626989796386650712713108850207681703229522836745157448972757808046602366228775959661307445907242381263630168570569342582784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1089373773812203576529342181104232763731223659125039597152708570454665303476929101129511519611210493124517846383138296471854905757099846760327478983047247633 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 5510085006946923995917003755149993032981822346261266606410703138482704122774810399543972082301826658269317882460901619841395729261626300680477081600000000000) * (53809423895966054647626989796386650712713108850207681703229522836745157448972757808046602366228775959661307445907242381263630168570569342582784000000000000000000000 : Int) = (26659434701159018115715219943598349808835002454106364132380975558564477824838339506030776222109006031493492326166223355947370156777223100357054558506241052493844087 : Int) * 5510085006946923995917003755149993032981822346261266606410703138482704122774810399543972082301826658269317882460901619841395729261626300680477081600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P07LogY) * q11EdgeS000G031082P07LogP6) / ((1 : Rat) - (q11EdgeS000G031082P07LogY ^ 2))))) + ((q11EdgeS000G031082P07LogUp - q11EdgeS000G031082P07LogDown) / q11EdgeS000G031082P07LogDown)) + ((q11EdgeS000G031082P07LogK : Rat) * L2.hi)) = N3.frac (26659434701159018115715219943598349808835002454106364132380975558564477824838339506030776222109006031493492326166223355947370156777223100357054558506241052493844087) (53809423895966054647626989796386650712713108850207681703229522836745157448972757808046602366228775959661307445907242381263630168570569342582784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (53809423895966054647626989796386650712713108850207681703229522836745157448972757808046602366228775959661307445907242381263630168570569342582784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544743956011 : Int) * 53809423895966054647626989796386650712713108850207681703229522836745157448972757808046602366228775959661307445907242381263630168570569342582784000000000000000000000 ≤ (26659434701081447159646045106905790419317244155825826170416354247046566921212090923430197571965052328531891780109961300309543348443341536107257320798183718483292553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12657240740015760315510060029597150357888976216153289005197652213937877629356368637640745397005885705336203850321736572193267368861498895788975893865532809048752128 rfl
  have hInt115 : (26659434701081447159646045106905790419317244155825826170416354247046566921212090923430197571965052328531891780109961300309543348443341536107257320798183718483292553 : Int) * 1099511627776 < ((544743956011 : Int)+1) * 53809423895966054647626989796386650712713108850207681703229522836745157448972757808046602366228775959661307445907242381263630168570569342582784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41152183155950294332116929766789500354824132634054392698031870622807279819616389170405856969222890254325103595585505809070362799709070446793808106134467190951247871 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P07LogY) * q11EdgeS000G031082P07LogP6) / ((1 : Rat) - (q11EdgeS000G031082P07LogY ^ 2))))) + ((q11EdgeS000G031082P07LogK : Rat) * L2.lo))) = N3.frac (544743956011) 1099511627776 := root129_rdn_cert (544743956011 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (53809423895966054647626989796386650712713108850207681703229522836745157448972757808046602366228775959661307445907242381263630168570569342582784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544743956013 : Int)-1) * 53809423895966054647626989796386650712713108850207681703229522836745157448972757808046602366228775959661307445907242381263630168570569342582784000000000000000000000 < (26659434701159018115715219943598349808835002454106364132380975558564477824838339506030776222109006031493492326166223355947370156777223100357054558506241052493844087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44137985019808716816858016669433757846141903826627960452446324402228360355958633688885495698469318162286046476785326141286518400982618663540718682541976316922560511 rfl
  have hInt119 : (26659434701159018115715219943598349808835002454106364132380975558564477824838339506030776222109006031493492326166223355947370156777223100357054558506241052493844087 : Int) * 1099511627776 ≤ (544743956013 : Int) * 53809423895966054647626989796386650712713108850207681703229522836745157448972757808046602366228775959661307445907242381263630168570569342582784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9671438876157337830768973126952892866571205023579721250783198434516797093014124119161106667759457797375260969121916239977111767587950679042065317458023683077439488 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P07LogY) * q11EdgeS000G031082P07LogP6) / ((1 : Rat) - (q11EdgeS000G031082P07LogY ^ 2))))) + ((q11EdgeS000G031082P07LogUp - q11EdgeS000G031082P07LogDown) / q11EdgeS000G031082P07LogDown)) + ((q11EdgeS000G031082P07LogK : Rat) * L2.hi))) = N3.frac (544743956013) 1099511627776 := root129_rup_cert (544743956013 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G031082P07LogPositive.lo = N3.frac (544743956011) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G031082P07LogPositive.hi = N3.frac (544743956013) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544743956011 : Int) * 1099511627776 = (544743956011 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P07LogY) * q11EdgeS000G031082P07LogP6) / ((1 : Rat) - (q11EdgeS000G031082P07LogY ^ 2))))) + ((q11EdgeS000G031082P07LogK : Rat) * L2.lo))) = q11EdgeS000G031082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544743956013 : Int) * 1099511627776 = (544743956013 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G031082P07LogY * q11EdgeS000G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P07LogY) * q11EdgeS000G031082P07LogP6) / ((1 : Rat) - (q11EdgeS000G031082P07LogY ^ 2))))) + ((q11EdgeS000G031082P07LogUp - q11EdgeS000G031082P07LogDown) / q11EdgeS000G031082P07LogDown)) + ((q11EdgeS000G031082P07LogK : Rat) * L2.hi))) = q11EdgeS000G031082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G031082P07LogValue : QI := ⟨((544743956011 : Rat) / 1099511627776), ((544743956013 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G031082P07LogValue_exact : logI q11EdgeS000G031082P07LogArgument = q11EdgeS000G031082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G031082P07LogArgument q11EdgeS000G031082P07LogK q11EdgeS000G031082P07LogPositive q11EdgeS000G031082P07LogValue q11EdgeS000G031082P07LogK_exact q11EdgeS000G031082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P07LogArgument = N3.frac (641851716698701573194471827975012169318809) (391081338154695759658586236156015781640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (391081338154695759658586236156015781640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391081338154695759658586236156015781640624 rfl
  have hInt7 : (0 : Int) * 391081338154695759658586236156015781640625 < (641851716698701573194471827975012169318809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641851716698701573194471827975012169318808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G031082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082P07LogPositive.lo = N3.frac (544743956011) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G031082P07LogPositive.hi = N3.frac (544743956013) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G031082P07LogValue.lo = N3.frac (544743956011) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G031082P07LogValue.hi = N3.frac (544743956013) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (544743956011 : Int) * 1099511627776 = (544743956011 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G031082P07LogPositive.lo = q11EdgeS000G031082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (544743956013 : Int) * 1099511627776 = (544743956013 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G031082P07LogPositive.hi = q11EdgeS000G031082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G031082P07AtanMagnitude : Rat := ((800409597952086879803 : Rat) / 34586011693750000000)
def q11EdgeS000G031082P07AtanReduced : Rat := ((34586011693750000000 : Rat) / 800409597952086879803)
def q11EdgeS000G031082P07AtanRatio : Rat := ((34586011693750000000 : Rat) / 800409597952086879803)
def q11EdgeS000G031082P07AtanDown : Rat := ((47510327353 : Rat) / 1099511627776)
def q11EdgeS000G031082P07AtanUp : Rat := ((23755163677 : Rat) / 549755813888)
def q11EdgeS000G031082P07AtanIndex : Nat := 0
theorem q11EdgeS000G031082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G031082P07AtanArgument = q11EdgeS000G031082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G031082P07AtanArgument = N3.frac (800409597952086879803) (34586011693750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34586011693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34586011693749999999 rfl
  have hInt5 : (0 : Int) * 34586011693750000000 ≤ (800409597952086879803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800409597952086879803 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G031082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G031082P07AtanMagnitude = N3.frac (800409597952086879803) (34586011693750000000) := rfl
  have hInt8 : (34586011693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34586011693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800409597952086879803 : Int) * 34586011693750000000 = (800409597952086879803 : Int) * 34586011693750000000 := rfl
  have hBridge11 : q11EdgeS000G031082P07AtanArgument = q11EdgeS000G031082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G031082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G031082P07AtanMagnitude = q11EdgeS000G031082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G031082P07AtanMagnitude = N3.frac (800409597952086879803) (34586011693750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34586011693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34586011693749999999 rfl
  have hInt5 : (1 : Int) * 34586011693750000000 < (800409597952086879803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 765823586258336879802 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G031082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34586011693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (800409597952086879803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800409597952086879803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34586011693750000000 * (800409597952086879803 : Int) = (34586011693750000000 : Int) * 1 * (800409597952086879803 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G031082P07AtanMagnitude) = N3.frac (34586011693750000000) (800409597952086879803) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G031082P07AtanReduced = N3.frac (34586011693750000000) (800409597952086879803) := rfl
  have hInt14 : (800409597952086879803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (800409597952086879803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34586011693750000000 : Int) * 800409597952086879803 = (34586011693750000000 : Int) * 800409597952086879803 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G031082P07AtanMagnitude) = q11EdgeS000G031082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G031082P07AtanIndex_exact : atIdx q11EdgeS000G031082P07AtanReduced = q11EdgeS000G031082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G031082P07AtanReduced = N3.frac (34586011693750000000) (800409597952086879803) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (800409597952086879803 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800409597952086879802 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (34586011693750000000 : Int) * 8 < (1 : Int) * 800409597952086879803 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523721504402086879802 rfl
  have hBridge13 : q11EdgeS000G031082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G031082P07AtanIndex]
theorem q11EdgeS000G031082P07AtanRatio_exact : (q11EdgeS000G031082P07AtanReduced - (q11EdgeS000G031082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G031082P07AtanReduced * ((q11EdgeS000G031082P07AtanIndex : Rat) / 4)) = q11EdgeS000G031082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G031082P07AtanReduced = N3.frac (34586011693750000000) (800409597952086879803) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G031082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G031082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G031082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G031082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (800409597952086879803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800409597952086879803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34586011693750000000 : Int) * 1 - (0 : Int) * 800409597952086879803) * (800409597952086879803 : Int) = (34586011693750000000 : Int) * 800409597952086879803 * 1 := rfl
  have hBridge16 : (q11EdgeS000G031082P07AtanReduced - ((q11EdgeS000G031082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (34586011693750000000) (800409597952086879803) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (800409597952086879803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34586011693750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 800409597952086879803 * 1 := rfl
  have hBridge22 : (q11EdgeS000G031082P07AtanReduced * ((q11EdgeS000G031082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G031082P07AtanReduced * ((q11EdgeS000G031082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (800409597952086879803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (800409597952086879803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34586011693750000000 : Int) * 1 * (800409597952086879803 : Int) = (34586011693750000000 : Int) * 800409597952086879803 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082P07AtanReduced - ((q11EdgeS000G031082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082P07AtanReduced * ((q11EdgeS000G031082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34586011693750000000) (800409597952086879803) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G031082P07AtanRatio = N3.frac (34586011693750000000) (800409597952086879803) := rfl
  have hInt35 : (800409597952086879803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (800409597952086879803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (34586011693750000000 : Int) * 800409597952086879803 = (34586011693750000000 : Int) * 800409597952086879803 := rfl
  have hBridge38 : ((q11EdgeS000G031082P07AtanReduced - ((q11EdgeS000G031082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082P07AtanReduced * ((q11EdgeS000G031082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G031082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G031082P07AtanDown_exact : rdn q11EdgeS000G031082P07AtanRatio = q11EdgeS000G031082P07AtanDown := by
  have hBridge1 : q11EdgeS000G031082P07AtanRatio = N3.frac (34586011693750000000) (800409597952086879803) := rfl
  have hInt2 : 0 < (800409597952086879803 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (47510327353 : Int) * 800409597952086879803 ≤ (34586011693750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 488067236663105848541 rfl
  have hInt4 : (34586011693750000000 : Int) * 1099511627776 < ((47510327353 : Int)+1) * 800409597952086879803 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312342361288981031261 rfl
  have hBridge5 : (rdn q11EdgeS000G031082P07AtanRatio) = N3.frac (47510327353) 1099511627776 := root129_rdn_cert (47510327353 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082P07AtanDown = N3.frac (47510327353) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47510327353 : Int) * 1099511627776 = (47510327353 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G031082P07AtanRatio) = q11EdgeS000G031082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G031082P07AtanUp_exact : rup q11EdgeS000G031082P07AtanRatio = q11EdgeS000G031082P07AtanUp := by
  have hBridge1 : q11EdgeS000G031082P07AtanRatio = N3.frac (34586011693750000000) (800409597952086879803) := rfl
  have hInt2 : 0 < (800409597952086879803 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((47510327354 : Int)-1) * 800409597952086879803 < (34586011693750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 488067236663105848540 rfl
  have hInt4 : (34586011693750000000 : Int) * 1099511627776 ≤ (47510327354 : Int) * 800409597952086879803 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 312342361288981031262 rfl
  have hBridge5 : (rup q11EdgeS000G031082P07AtanRatio) = N3.frac (47510327354) 1099511627776 := root129_rup_cert (47510327354 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082P07AtanUp = N3.frac (23755163677) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47510327354 : Int) * 549755813888 = (23755163677 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G031082P07AtanRatio) = q11EdgeS000G031082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G031082P07AtanH0 : Rat := ((8941933321658979818784584052241275439371400814016208055870946493815858627220115772977640019039833798674083963783948568400373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G031082P07AtanH1 : Rat := ((2464304896800391625634475276896676620243085563710526524728790266801163625858202990566322168063427963 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G031082P07AtanH2 : Rat := ((1222794404894886428284613048818577626876269278573733827435364658647676014613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G031082P07AtanH3 : Rat := ((144478863555071282427734164280244656133970419860959 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G031082P07AtanH4 : Rat := ((13277868934914217941888455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G031082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082P07AtanP1 : Rat := ((2257231205189219986609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G031082P07AtanP2 : Rat := ((5095092713679978541802838071022310139318881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G031082P07AtanP3 : Rat := ((11500802266650671323341902062264905064175512554383768587200864529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G031082P07AtanP4 : Rat := ((25959969760994807796134383094081811704569849355078248771694763094153529879970603092161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G031082P07AtanP5 : Rat := ((58597653830286017130957290355088992973515941464320914703295393509932954476880708112373418978417358412872049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G031082P07AtanP6 : Rat := ((132268452776597219216246905031912088572186785743670544337948509894811327871180484568349102119736618929507741693985847605010391841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G031082P07AtanH6_exact : hsum (-q11EdgeS000G031082P07AtanDown ^ 2) 6 0 = q11EdgeS000G031082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G031082P07AtanDown = N3.frac (47510327353) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47510327353 : Int) * (47510327353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2257231205189219986609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P07AtanDown ^ 2) = (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) := pow_two q11EdgeS000G031082P07AtanDown
  have hBridge8 : (q11EdgeS000G031082P07AtanDown ^ 2) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P07AtanDown ^ 2)) = N3.frac (-2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G031082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G031082P07AtanH5_exact : hsum (-q11EdgeS000G031082P07AtanDown ^ 2) 5 1 = q11EdgeS000G031082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G031082P07AtanDown = N3.frac (47510327353) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47510327353 : Int) * (47510327353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2257231205189219986609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P07AtanDown ^ 2) = (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) := pow_two q11EdgeS000G031082P07AtanDown
  have hBridge8 : (q11EdgeS000G031082P07AtanDown ^ 2) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P07AtanDown ^ 2)) = N3.frac (-2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2257231205189219986609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P07AtanDown ^ 2)) * q11EdgeS000G031082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082P07AtanDown ^ 2)) * q11EdgeS000G031082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082P07AtanDown ^ 2)) * q11EdgeS000G031082P07AtanH6)) = q11EdgeS000G031082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P07AtanDown ^ 2) 5 0 q11EdgeS000G031082P07AtanH6 q11EdgeS000G031082P07AtanH5 q11EdgeS000G031082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7f22d5c1e3a098ee : q11EdgeS000G031082P07AtanH4 = N3.frac (13277868934914217941888455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G031082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P07AtanH4_exact : hsum (-q11EdgeS000G031082P07AtanDown ^ 2) 4 2 = q11EdgeS000G031082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G031082P07AtanDown = N3.frac (47510327353) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47510327353 : Int) * (47510327353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2257231205189219986609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P07AtanDown ^ 2) = (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) := pow_two q11EdgeS000G031082P07AtanDown
  have hBridge8 : (q11EdgeS000G031082P07AtanDown ^ 2) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P07AtanDown ^ 2)) = N3.frac (-2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P07AtanH4 = N3.frac (13277868934914217941888455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f22d5c1e3a098ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2257231205189219986609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2257231205189219986609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P07AtanDown ^ 2)) * q11EdgeS000G031082P07AtanH5) = N3.frac (-2257231205189219986609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2257231205189219986609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13277868934914217941888455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082P07AtanDown ^ 2)) * q11EdgeS000G031082P07AtanH5)) = N3.frac (13277868934914217941888455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13277868934914217941888455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13277868934914217941888455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082P07AtanDown ^ 2)) * q11EdgeS000G031082P07AtanH5)) = q11EdgeS000G031082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P07AtanDown ^ 2) 4 1 q11EdgeS000G031082P07AtanH5 q11EdgeS000G031082P07AtanH4 q11EdgeS000G031082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1fa4531f0a9a22f8 : q11EdgeS000G031082P07AtanH3 = N3.frac (144478863555071282427734164280244656133970419860959) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G031082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P07AtanH3_exact : hsum (-q11EdgeS000G031082P07AtanDown ^ 2) 3 3 = q11EdgeS000G031082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G031082P07AtanDown = N3.frac (47510327353) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47510327353 : Int) * (47510327353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2257231205189219986609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P07AtanDown ^ 2) = (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) := pow_two q11EdgeS000G031082P07AtanDown
  have hBridge8 : (q11EdgeS000G031082P07AtanDown ^ 2) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P07AtanDown ^ 2)) = N3.frac (-2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P07AtanH3 = N3.frac (144478863555071282427734164280244656133970419860959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1fa4531f0a9a22f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P07AtanH4 = N3.frac (13277868934914217941888455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f22d5c1e3a098ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2257231205189219986609 : Int) * (13277868934914217941888455 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-29971220098300924918662022666766115995271699095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P07AtanDown ^ 2)) * q11EdgeS000G031082P07AtanH4) = N3.frac (-29971220098300924918662022666766115995271699095) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-29971220098300924918662022666766115995271699095 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144478863555071282427734164280244656133970419860959 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082P07AtanDown ^ 2)) * q11EdgeS000G031082P07AtanH4)) = N3.frac (144478863555071282427734164280244656133970419860959) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144478863555071282427734164280244656133970419860959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144478863555071282427734164280244656133970419860959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082P07AtanDown ^ 2)) * q11EdgeS000G031082P07AtanH4)) = q11EdgeS000G031082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P07AtanDown ^ 2) 3 2 q11EdgeS000G031082P07AtanH4 q11EdgeS000G031082P07AtanH3 q11EdgeS000G031082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9cd4d2c710c43dce : q11EdgeS000G031082P07AtanH2 = N3.frac (1222794404894886428284613048818577626876269278573733827435364658647676014613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G031082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P07AtanH2_exact : hsum (-q11EdgeS000G031082P07AtanDown ^ 2) 2 4 = q11EdgeS000G031082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G031082P07AtanDown = N3.frac (47510327353) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47510327353 : Int) * (47510327353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2257231205189219986609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P07AtanDown ^ 2) = (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) := pow_two q11EdgeS000G031082P07AtanDown
  have hBridge8 : (q11EdgeS000G031082P07AtanDown ^ 2) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P07AtanDown ^ 2)) = N3.frac (-2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P07AtanH2 = N3.frac (1222794404894886428284613048818577626876269278573733827435364658647676014613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9cd4d2c710c43dce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P07AtanH3 = N3.frac (144478863555071282427734164280244656133970419860959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1fa4531f0a9a22f8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2257231205189219986609 : Int) * (144478863555071282427734164280244656133970419860959 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-326122199306782423322423839252980918435412392214022108581687769621898031 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P07AtanDown ^ 2)) * q11EdgeS000G031082P07AtanH3) = N3.frac (-326122199306782423322423839252980918435412392214022108581687769621898031) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-326122199306782423322423839252980918435412392214022108581687769621898031 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222794404894886428284613048818577626876269278573733827435364658647676014613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082P07AtanDown ^ 2)) * q11EdgeS000G031082P07AtanH3)) = N3.frac (1222794404894886428284613048818577626876269278573733827435364658647676014613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222794404894886428284613048818577626876269278573733827435364658647676014613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222794404894886428284613048818577626876269278573733827435364658647676014613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082P07AtanDown ^ 2)) * q11EdgeS000G031082P07AtanH3)) = q11EdgeS000G031082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P07AtanDown ^ 2) 2 3 q11EdgeS000G031082P07AtanH3 q11EdgeS000G031082P07AtanH2 q11EdgeS000G031082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dc2153887ecea59b : q11EdgeS000G031082P07AtanH1 = N3.frac (2464304896800391625634475276896676620243085563710526524728790266801163625858202990566322168063427963) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G031082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P07AtanH1_exact : hsum (-q11EdgeS000G031082P07AtanDown ^ 2) 1 5 = q11EdgeS000G031082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G031082P07AtanDown = N3.frac (47510327353) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47510327353 : Int) * (47510327353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2257231205189219986609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P07AtanDown ^ 2) = (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) := pow_two q11EdgeS000G031082P07AtanDown
  have hBridge8 : (q11EdgeS000G031082P07AtanDown ^ 2) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P07AtanDown ^ 2)) = N3.frac (-2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P07AtanH1 = N3.frac (2464304896800391625634475276896676620243085563710526524728790266801163625858202990566322168063427963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dc2153887ecea59b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P07AtanH2 = N3.frac (1222794404894886428284613048818577626876269278573733827435364658647676014613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9cd4d2c710c43dce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2257231205189219986609 : Int) * (1222794404894886428284613048818577626876269278573733827435364658647676014613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2760129688259519531774793729156072123038159611407424560042790233500157418436844710199042348317317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P07AtanDown ^ 2)) * q11EdgeS000G031082P07AtanH2) = N3.frac (-2760129688259519531774793729156072123038159611407424560042790233500157418436844710199042348317317) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2760129688259519531774793729156072123038159611407424560042790233500157418436844710199042348317317 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464304896800391625634475276896676620243085563710526524728790266801163625858202990566322168063427963 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082P07AtanDown ^ 2)) * q11EdgeS000G031082P07AtanH2)) = N3.frac (2464304896800391625634475276896676620243085563710526524728790266801163625858202990566322168063427963) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464304896800391625634475276896676620243085563710526524728790266801163625858202990566322168063427963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464304896800391625634475276896676620243085563710526524728790266801163625858202990566322168063427963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082P07AtanDown ^ 2)) * q11EdgeS000G031082P07AtanH2)) = q11EdgeS000G031082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P07AtanDown ^ 2) 1 4 q11EdgeS000G031082P07AtanH2 q11EdgeS000G031082P07AtanH1 q11EdgeS000G031082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_759865018364f11e : q11EdgeS000G031082P07AtanH0 = N3.frac (8941933321658979818784584052241275439371400814016208055870946493815858627220115772977640019039833798674083963783948568400373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G031082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P07AtanH0_exact : hsum (-q11EdgeS000G031082P07AtanDown ^ 2) 0 6 = q11EdgeS000G031082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G031082P07AtanDown = N3.frac (47510327353) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47510327353 : Int) * (47510327353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2257231205189219986609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P07AtanDown ^ 2) = (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) := pow_two q11EdgeS000G031082P07AtanDown
  have hBridge8 : (q11EdgeS000G031082P07AtanDown ^ 2) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P07AtanDown ^ 2)) = N3.frac (-2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P07AtanH0 = N3.frac (8941933321658979818784584052241275439371400814016208055870946493815858627220115772977640019039833798674083963783948568400373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_759865018364f11e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P07AtanH1 = N3.frac (2464304896800391625634475276896676620243085563710526524728790266801163625858202990566322168063427963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dc2153887ecea59b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2257231205189219986609 : Int) * (2464304896800391625634475276896676620243085563710526524728790266801163625858202990566322168063427963 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5562505912158444373175878749160705181029758137051416087288176597485383068238966414081130075843787251320527101621496147467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P07AtanDown ^ 2)) * q11EdgeS000G031082P07AtanH1) = N3.frac (-5562505912158444373175878749160705181029758137051416087288176597485383068238966414081130075843787251320527101621496147467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5562505912158444373175878749160705181029758137051416087288176597485383068238966414081130075843787251320527101621496147467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8941933321658979818784584052241275439371400814016208055870946493815858627220115772977640019039833798674083963783948568400373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082P07AtanDown ^ 2)) * q11EdgeS000G031082P07AtanH1)) = N3.frac (8941933321658979818784584052241275439371400814016208055870946493815858627220115772977640019039833798674083963783948568400373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8941933321658979818784584052241275439371400814016208055870946493815858627220115772977640019039833798674083963783948568400373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8941933321658979818784584052241275439371400814016208055870946493815858627220115772977640019039833798674083963783948568400373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082P07AtanDown ^ 2)) * q11EdgeS000G031082P07AtanH1)) = q11EdgeS000G031082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P07AtanDown ^ 2) 0 5 q11EdgeS000G031082P07AtanH1 q11EdgeS000G031082P07AtanH0 q11EdgeS000G031082P07AtanH1_exact hBridge33
theorem q11EdgeS000G031082P07AtanP0_exact : (q11EdgeS000G031082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G031082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G031082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e4762d8617353d1f : q11EdgeS000G031082P07AtanP1 = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G031082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P07AtanP1_exact : (q11EdgeS000G031082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G031082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G031082P07AtanP1 = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e4762d8617353d1f
  have hBridge2 : q11EdgeS000G031082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082P07AtanDown = N3.frac (47510327353) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47510327353 : Int) * (47510327353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2257231205189219986609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P07AtanDown ^ 2) = (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) := pow_two q11EdgeS000G031082P07AtanDown
  have hBridge10 : (q11EdgeS000G031082P07AtanDown ^ 2) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2257231205189219986609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2257231205189219986609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P07AtanP0 * (q11EdgeS000G031082P07AtanDown ^ 2)) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2257231205189219986609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2257231205189219986609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P07AtanP0 * (q11EdgeS000G031082P07AtanDown ^ 2)) = q11EdgeS000G031082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P07AtanDown ^ 2) 0 q11EdgeS000G031082P07AtanP0 q11EdgeS000G031082P07AtanP1 q11EdgeS000G031082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_15dc2c9677cb5d5e : q11EdgeS000G031082P07AtanP2 = N3.frac (5095092713679978541802838071022310139318881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G031082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P07AtanP2_exact : (q11EdgeS000G031082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G031082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G031082P07AtanP2 = N3.frac (5095092713679978541802838071022310139318881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_15dc2c9677cb5d5e
  have hBridge2 : q11EdgeS000G031082P07AtanP1 = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e4762d8617353d1f
  have hBridge3 : q11EdgeS000G031082P07AtanDown = N3.frac (47510327353) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47510327353 : Int) * (47510327353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2257231205189219986609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P07AtanDown ^ 2) = (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) := pow_two q11EdgeS000G031082P07AtanDown
  have hBridge10 : (q11EdgeS000G031082P07AtanDown ^ 2) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2257231205189219986609 : Int) * (2257231205189219986609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5095092713679978541802838071022310139318881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P07AtanP1 * (q11EdgeS000G031082P07AtanDown ^ 2)) = N3.frac (5095092713679978541802838071022310139318881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5095092713679978541802838071022310139318881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5095092713679978541802838071022310139318881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P07AtanP1 * (q11EdgeS000G031082P07AtanDown ^ 2)) = q11EdgeS000G031082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P07AtanDown ^ 2) 1 q11EdgeS000G031082P07AtanP1 q11EdgeS000G031082P07AtanP2 q11EdgeS000G031082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9b99255b8c0ea9ae : q11EdgeS000G031082P07AtanP3 = N3.frac (11500802266650671323341902062264905064175512554383768587200864529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G031082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P07AtanP3_exact : (q11EdgeS000G031082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G031082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G031082P07AtanP3 = N3.frac (11500802266650671323341902062264905064175512554383768587200864529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b99255b8c0ea9ae
  have hBridge2 : q11EdgeS000G031082P07AtanP2 = N3.frac (5095092713679978541802838071022310139318881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_15dc2c9677cb5d5e
  have hBridge3 : q11EdgeS000G031082P07AtanDown = N3.frac (47510327353) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47510327353 : Int) * (47510327353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2257231205189219986609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P07AtanDown ^ 2) = (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) := pow_two q11EdgeS000G031082P07AtanDown
  have hBridge10 : (q11EdgeS000G031082P07AtanDown ^ 2) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5095092713679978541802838071022310139318881 : Int) * (2257231205189219986609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (11500802266650671323341902062264905064175512554383768587200864529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P07AtanP2 * (q11EdgeS000G031082P07AtanDown ^ 2)) = N3.frac (11500802266650671323341902062264905064175512554383768587200864529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11500802266650671323341902062264905064175512554383768587200864529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (11500802266650671323341902062264905064175512554383768587200864529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P07AtanP2 * (q11EdgeS000G031082P07AtanDown ^ 2)) = q11EdgeS000G031082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P07AtanDown ^ 2) 2 q11EdgeS000G031082P07AtanP2 q11EdgeS000G031082P07AtanP3 q11EdgeS000G031082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7d32ac3d560bccc8 : q11EdgeS000G031082P07AtanP4 = N3.frac (25959969760994807796134383094081811704569849355078248771694763094153529879970603092161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G031082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P07AtanP4_exact : (q11EdgeS000G031082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G031082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G031082P07AtanP4 = N3.frac (25959969760994807796134383094081811704569849355078248771694763094153529879970603092161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7d32ac3d560bccc8
  have hBridge2 : q11EdgeS000G031082P07AtanP3 = N3.frac (11500802266650671323341902062264905064175512554383768587200864529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b99255b8c0ea9ae
  have hBridge3 : q11EdgeS000G031082P07AtanDown = N3.frac (47510327353) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47510327353 : Int) * (47510327353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2257231205189219986609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P07AtanDown ^ 2) = (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) := pow_two q11EdgeS000G031082P07AtanDown
  have hBridge10 : (q11EdgeS000G031082P07AtanDown ^ 2) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11500802266650671323341902062264905064175512554383768587200864529 : Int) * (2257231205189219986609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (25959969760994807796134383094081811704569849355078248771694763094153529879970603092161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P07AtanP3 * (q11EdgeS000G031082P07AtanDown ^ 2)) = N3.frac (25959969760994807796134383094081811704569849355078248771694763094153529879970603092161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25959969760994807796134383094081811704569849355078248771694763094153529879970603092161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (25959969760994807796134383094081811704569849355078248771694763094153529879970603092161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P07AtanP3 * (q11EdgeS000G031082P07AtanDown ^ 2)) = q11EdgeS000G031082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P07AtanDown ^ 2) 3 q11EdgeS000G031082P07AtanP3 q11EdgeS000G031082P07AtanP4 q11EdgeS000G031082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bbcb63a8caf81ef1 : q11EdgeS000G031082P07AtanP5 = N3.frac (58597653830286017130957290355088992973515941464320914703295393509932954476880708112373418978417358412872049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G031082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P07AtanP5_exact : (q11EdgeS000G031082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G031082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G031082P07AtanP5 = N3.frac (58597653830286017130957290355088992973515941464320914703295393509932954476880708112373418978417358412872049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bbcb63a8caf81ef1
  have hBridge2 : q11EdgeS000G031082P07AtanP4 = N3.frac (25959969760994807796134383094081811704569849355078248771694763094153529879970603092161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7d32ac3d560bccc8
  have hBridge3 : q11EdgeS000G031082P07AtanDown = N3.frac (47510327353) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47510327353 : Int) * (47510327353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2257231205189219986609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P07AtanDown ^ 2) = (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) := pow_two q11EdgeS000G031082P07AtanDown
  have hBridge10 : (q11EdgeS000G031082P07AtanDown ^ 2) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25959969760994807796134383094081811704569849355078248771694763094153529879970603092161 : Int) * (2257231205189219986609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (58597653830286017130957290355088992973515941464320914703295393509932954476880708112373418978417358412872049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P07AtanP4 * (q11EdgeS000G031082P07AtanDown ^ 2)) = N3.frac (58597653830286017130957290355088992973515941464320914703295393509932954476880708112373418978417358412872049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58597653830286017130957290355088992973515941464320914703295393509932954476880708112373418978417358412872049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (58597653830286017130957290355088992973515941464320914703295393509932954476880708112373418978417358412872049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P07AtanP4 * (q11EdgeS000G031082P07AtanDown ^ 2)) = q11EdgeS000G031082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P07AtanDown ^ 2) 4 q11EdgeS000G031082P07AtanP4 q11EdgeS000G031082P07AtanP5 q11EdgeS000G031082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a79360e8d181e751 : q11EdgeS000G031082P07AtanP6 = N3.frac (132268452776597219216246905031912088572186785743670544337948509894811327871180484568349102119736618929507741693985847605010391841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G031082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P07AtanP6_exact : (q11EdgeS000G031082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G031082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G031082P07AtanP6 = N3.frac (132268452776597219216246905031912088572186785743670544337948509894811327871180484568349102119736618929507741693985847605010391841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a79360e8d181e751
  have hBridge2 : q11EdgeS000G031082P07AtanP5 = N3.frac (58597653830286017130957290355088992973515941464320914703295393509932954476880708112373418978417358412872049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bbcb63a8caf81ef1
  have hBridge3 : q11EdgeS000G031082P07AtanDown = N3.frac (47510327353) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47510327353 : Int) * (47510327353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2257231205189219986609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P07AtanDown ^ 2) = (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanDown) := pow_two q11EdgeS000G031082P07AtanDown
  have hBridge10 : (q11EdgeS000G031082P07AtanDown ^ 2) = N3.frac (2257231205189219986609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58597653830286017130957290355088992973515941464320914703295393509932954476880708112373418978417358412872049 : Int) * (2257231205189219986609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (132268452776597219216246905031912088572186785743670544337948509894811327871180484568349102119736618929507741693985847605010391841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P07AtanP5 * (q11EdgeS000G031082P07AtanDown ^ 2)) = N3.frac (132268452776597219216246905031912088572186785743670544337948509894811327871180484568349102119736618929507741693985847605010391841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132268452776597219216246905031912088572186785743670544337948509894811327871180484568349102119736618929507741693985847605010391841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (132268452776597219216246905031912088572186785743670544337948509894811327871180484568349102119736618929507741693985847605010391841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P07AtanP5 * (q11EdgeS000G031082P07AtanDown ^ 2)) = q11EdgeS000G031082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P07AtanDown ^ 2) 5 q11EdgeS000G031082P07AtanP5 q11EdgeS000G031082P07AtanP6 q11EdgeS000G031082P07AtanP5_exact hBridge19
def q11EdgeS000G031082P07AtanSeries : QI := ⟨((6676709109034234906026564347873956294708845885818653043847751905299172009448006513826377066565340674915697744817648935403366619398702708586336036193093119973727 : Rat) / (45045 * 2 ^ 520)), ((6676709109174854113024482422880863082311089462246075087490990743666264222002197537139560687417174097493087799990272204168272007198236354118887859180397526181537 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G031082P07AtanShifted : QI := ⟨((6676709109034234906026564347873956294708845885818653043847751905299172009448006513826377066565340674915697744817648935403366619398702708586336036193093119973727 : Rat) / (45045 * 2 ^ 520)), ((6676709109174854113024482422880863082311089462246075087490990743666264222002197537139560687417174097493087799990272204168272007198236354118887859180397526181537 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G031082P07AtanPositive : QI := ⟨((4504926475781385158069779836586857174709725951400161040041854890176094013760787575983384231848457273430478069209765927487845098325744706394521800782815626345070866240130374307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4504926475784067256606671394309108400641478020495085498303783317321183739121078580919806877466747258414819534257728332117309937663400856900698887095317962785331820005254374749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G031082P07AtanValue : QI := ⟨((839814017593 : Rat) / 549755813888), ((419907008797 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_8771f54281a4f315 : q11EdgeS000G031082P07AtanSeries.lo = N3.frac (6676709109034234906026564347873956294708845885818653043847751905299172009448006513826377066565340674915697744817648935403366619398702708586336036193093119973727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5dd87a34e29fa71e : q11EdgeS000G031082P07AtanSeries.hi = N3.frac (6676709109174854113024482422880863082311089462246075087490990743666264222002197537139560687417174097493087799990272204168272007198236354118887859180397526181537) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P07AtanSeries_exact : atser q11EdgeS000G031082P07AtanRatio = q11EdgeS000G031082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G031082P07AtanRatio q11EdgeS000G031082P07AtanDown q11EdgeS000G031082P07AtanUp q11EdgeS000G031082P07AtanH0 q11EdgeS000G031082P07AtanP6 q11EdgeS000G031082P07AtanSeries
    q11EdgeS000G031082P07AtanDown_exact q11EdgeS000G031082P07AtanUp_exact q11EdgeS000G031082P07AtanH0_exact q11EdgeS000G031082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P07AtanDown = N3.frac (47510327353) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G031082P07AtanUp = N3.frac (23755163677) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G031082P07AtanH0 = N3.frac (8941933321658979818784584052241275439371400814016208055870946493815858627220115772977640019039833798674083963783948568400373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_759865018364f11e
  have hBridge7 : q11EdgeS000G031082P07AtanP6 = N3.frac (132268452776597219216246905031912088572186785743670544337948509894811327871180484568349102119736618929507741693985847605010391841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a79360e8d181e751
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (47510327353 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47510327353 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G031082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (47510327353 : Int) * (8941933321658979818784584052241275439371400814016208055870946493815858627220115772977640019039833798674083963783948568400373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (424834179280716776222476206911926249462774157220080715382184381443139033481996896760726308853975656521719226476783193051617432797302669 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanH0) = N3.frac (424834179280716776222476206911926249462774157220080715382184381443139033481996896760726308853975656521719226476783193051617432797302669) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47510327353 : Int) * (132268452776597219216246905031912088572186785743670544337948509894811327871180484568349102119736618929507741693985847605010391841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6284117489890955662393392554139246239582524561742661109279634365561045783332397436387430744492312967482329239029034371063214759332710326873 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanP6) = N3.frac (6284117489890955662393392554139246239582524561742661109279634365561045783332397436387430744492312967482329239029034371063214759332710326873) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6284117489890955662393392554139246239582524561742661109279634365561045783332397436387430744492312967482329239029034371063214759332710326873 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6284117489890955662393392554139246239582524561742661109279634365561045783332397436387430744492312967482329239029034371063214759332710326873 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanP6) / (13 : Rat)) = N3.frac (6284117489890955662393392554139246239582524561742661109279634365561045783332397436387430744492312967482329239029034371063214759332710326873) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((424834179280716776222476206911926249462774157220080715382184381443139033481996896760726308853975656521719226476783193051617432797302669 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6284117489890955662393392554139246239582524561742661109279634365561045783332397436387430744492312967482329239029034371063214759332710326873 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6676709109034234906026564347873956294708845885818653043847751905299172009448006513826377066565340674915697744817648935403366619398702708586336036193093119973727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanH0) - ((q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanP6) / (13 : Rat))) = N3.frac (6676709109034234906026564347873956294708845885818653043847751905299172009448006513826377066565340674915697744817648935403366619398702708586336036193093119973727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((424834179280716776222476206911926249462774157220080715382184381443139033481996896760726308853975656521719226476783193051617432797302669 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6284117489890955662393392554139246239582524561742661109279634365561045783332397436387430744492312967482329239029034371063214759332710326873 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6676709109034234949575498552818279035095056286003629484154647118175813496755872667164424345058854909080592804149377800055908245869910900054414318368775685203617 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanH0) + ((q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanP6) / (13 : Rat))) = N3.frac (6676709109034234949575498552818279035095056286003629484154647118175813496755872667164424345058854909080592804149377800055908245869910900054414318368775685203617) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23755163677 : Int) * 1099511627776 - (47510327353 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G031082P07AtanUp - q11EdgeS000G031082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6676709109034234949575498552818279035095056286003629484154647118175813496755872667164424345058854909080592804149377800055908245869910900054414318368775685203617 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6676709109174854113024482422880863082311089462246075087490990743666264222002197537139560687417174097493087799990272204168272007198236354118887859180397526181537 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanH0) + ((q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G031082P07AtanUp - q11EdgeS000G031082P07AtanDown)) = N3.frac (6676709109174854113024482422880863082311089462246075087490990743666264222002197537139560687417174097493087799990272204168272007198236354118887859180397526181537) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G031082P07AtanSeries.lo = N3.frac (6676709109034234906026564347873956294708845885818653043847751905299172009448006513826377066565340674915697744817648935403366619398702708586336036193093119973727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8771f54281a4f315
  have hBridge52 : q11EdgeS000G031082P07AtanSeries.hi = N3.frac (6676709109174854113024482422880863082311089462246075087490990743666264222002197537139560687417174097493087799990272204168272007198236354118887859180397526181537) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5dd87a34e29fa71e
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6676709109034234906026564347873956294708845885818653043847751905299172009448006513826377066565340674915697744817648935403366619398702708586336036193093119973727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6676709109034234906026564347873956294708845885818653043847751905299172009448006513826377066565340674915697744817648935403366619398702708586336036193093119973727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanH0) - ((q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanP6) / (13 : Rat))) = q11EdgeS000G031082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6676709109174854113024482422880863082311089462246075087490990743666264222002197537139560687417174097493087799990272204168272007198236354118887859180397526181537 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6676709109174854113024482422880863082311089462246075087490990743666264222002197537139560687417174097493087799990272204168272007198236354118887859180397526181537 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanH0) + ((q11EdgeS000G031082P07AtanDown * q11EdgeS000G031082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G031082P07AtanUp - q11EdgeS000G031082P07AtanDown)) = q11EdgeS000G031082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c4f93338aa1ea3c3 : q11EdgeS000G031082P07AtanShifted.lo = N3.frac (6676709109034234906026564347873956294708845885818653043847751905299172009448006513826377066565340674915697744817648935403366619398702708586336036193093119973727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca55b88dc1d74f68 : q11EdgeS000G031082P07AtanShifted.hi = N3.frac (6676709109174854113024482422880863082311089462246075087490990743666264222002197537139560687417174097493087799990272204168272007198236354118887859180397526181537) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P07AtanShifted_exact : atanS q11EdgeS000G031082P07AtanReduced = q11EdgeS000G031082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G031082P07AtanReduced q11EdgeS000G031082P07AtanRatio q11EdgeS000G031082P07AtanIndex q11EdgeS000G031082P07AtanSeries q11EdgeS000G031082P07AtanShifted
    q11EdgeS000G031082P07AtanIndex_exact q11EdgeS000G031082P07AtanRatio_exact q11EdgeS000G031082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P07AtanSeries.lo = N3.frac (6676709109034234906026564347873956294708845885818653043847751905299172009448006513826377066565340674915697744817648935403366619398702708586336036193093119973727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8771f54281a4f315
  have hBridge5 : q11EdgeS000G031082P07AtanSeries.hi = N3.frac (6676709109174854113024482422880863082311089462246075087490990743666264222002197537139560687417174097493087799990272204168272007198236354118887859180397526181537) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5dd87a34e29fa71e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6676709109034234906026564347873956294708845885818653043847751905299172009448006513826377066565340674915697744817648935403366619398702708586336036193093119973727 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6676709109034234906026564347873956294708845885818653043847751905299172009448006513826377066565340674915697744817648935403366619398702708586336036193093119973727 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G031082P07AtanSeries.lo) = N3.frac (6676709109034234906026564347873956294708845885818653043847751905299172009448006513826377066565340674915697744817648935403366619398702708586336036193093119973727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6676709109174854113024482422880863082311089462246075087490990743666264222002197537139560687417174097493087799990272204168272007198236354118887859180397526181537 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6676709109174854113024482422880863082311089462246075087490990743666264222002197537139560687417174097493087799990272204168272007198236354118887859180397526181537 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G031082P07AtanSeries.hi) = N3.frac (6676709109174854113024482422880863082311089462246075087490990743666264222002197537139560687417174097493087799990272204168272007198236354118887859180397526181537) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G031082P07AtanShifted.lo = N3.frac (6676709109034234906026564347873956294708845885818653043847751905299172009448006513826377066565340674915697744817648935403366619398702708586336036193093119973727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4f93338aa1ea3c3
  have hBridge17 : q11EdgeS000G031082P07AtanShifted.hi = N3.frac (6676709109174854113024482422880863082311089462246075087490990743666264222002197537139560687417174097493087799990272204168272007198236354118887859180397526181537) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca55b88dc1d74f68
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6676709109034234906026564347873956294708845885818653043847751905299172009448006513826377066565340674915697744817648935403366619398702708586336036193093119973727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6676709109034234906026564347873956294708845885818653043847751905299172009448006513826377066565340674915697744817648935403366619398702708586336036193093119973727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G031082P07AtanSeries.lo) = q11EdgeS000G031082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6676709109174854113024482422880863082311089462246075087490990743666264222002197537139560687417174097493087799990272204168272007198236354118887859180397526181537 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6676709109174854113024482422880863082311089462246075087490990743666264222002197537139560687417174097493087799990272204168272007198236354118887859180397526181537 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G031082P07AtanSeries.hi) = q11EdgeS000G031082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G031082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5d9568f9f2bd43d6 : q11EdgeS000G031082P07AtanPositive.lo = N3.frac (4504926475781385158069779836586857174709725951400161040041854890176094013760787575983384231848457273430478069209765927487845098325744706394521800782815626345070866240130374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e9651f1290b0321 : q11EdgeS000G031082P07AtanPositive.hi = N3.frac (4504926475784067256606671394309108400641478020495085498303783317321183739121078580919806877466747258414819534257728332117309937663400856900698887095317962785331820005254374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P07AtanPositive_exact : atanP q11EdgeS000G031082P07AtanMagnitude = q11EdgeS000G031082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G031082P07AtanMagnitude q11EdgeS000G031082P07AtanReduced q11EdgeS000G031082P07AtanShifted q11EdgeS000G031082P07AtanPositive
    q11EdgeS000G031082P07AtanReduced_exact q11EdgeS000G031082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P07AtanMagnitude = N3.frac (800409597952086879803) (34586011693750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34586011693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34586011693749999999 rfl
  have hInt7 : (1 : Int) * 34586011693750000000 < (800409597952086879803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 765823586258336879802 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G031082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G031082P07AtanShifted.lo = N3.frac (6676709109034234906026564347873956294708845885818653043847751905299172009448006513826377066565340674915697744817648935403366619398702708586336036193093119973727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4f93338aa1ea3c3
  have hBridge24 : q11EdgeS000G031082P07AtanShifted.hi = N3.frac (6676709109174854113024482422880863082311089462246075087490990743666264222002197537139560687417174097493087799990272204168272007198236354118887859180397526181537) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca55b88dc1d74f68
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6676709109174854113024482422880863082311089462246075087490990743666264222002197537139560687417174097493087799990272204168272007198236354118887859180397526181537 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4504926475781385158069779836586857174709725951400161040041854890176094013760787575983384231848457273430478069209765927487845098325744706394521800782815626345070866240130374307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082P07AtanShifted.hi) = N3.frac (4504926475781385158069779836586857174709725951400161040041854890176094013760787575983384231848457273430478069209765927487845098325744706394521800782815626345070866240130374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6676709109034234906026564347873956294708845885818653043847751905299172009448006513826377066565340674915697744817648935403366619398702708586336036193093119973727 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4504926475784067256606671394309108400641478020495085498303783317321183739121078580919806877466747258414819534257728332117309937663400856900698887095317962785331820005254374749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082P07AtanShifted.lo) = N3.frac (4504926475784067256606671394309108400641478020495085498303783317321183739121078580919806877466747258414819534257728332117309937663400856900698887095317962785331820005254374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G031082P07AtanPositive.lo = N3.frac (4504926475781385158069779836586857174709725951400161040041854890176094013760787575983384231848457273430478069209765927487845098325744706394521800782815626345070866240130374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d9568f9f2bd43d6
  have hBridge46 : q11EdgeS000G031082P07AtanPositive.hi = N3.frac (4504926475784067256606671394309108400641478020495085498303783317321183739121078580919806877466747258414819534257728332117309937663400856900698887095317962785331820005254374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e9651f1290b0321
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4504926475781385158069779836586857174709725951400161040041854890176094013760787575983384231848457273430478069209765927487845098325744706394521800782815626345070866240130374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4504926475781385158069779836586857174709725951400161040041854890176094013760787575983384231848457273430478069209765927487845098325744706394521800782815626345070866240130374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082P07AtanShifted.hi) = q11EdgeS000G031082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4504926475784067256606671394309108400641478020495085498303783317321183739121078580919806877466747258414819534257728332117309937663400856900698887095317962785331820005254374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4504926475784067256606671394309108400641478020495085498303783317321183739121078580919806877466747258414819534257728332117309937663400856900698887095317962785331820005254374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082P07AtanShifted.lo) = q11EdgeS000G031082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G031082P07AtanValue_exact : atanI q11EdgeS000G031082P07AtanArgument = q11EdgeS000G031082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G031082P07AtanArgument q11EdgeS000G031082P07AtanMagnitude q11EdgeS000G031082P07AtanPositive q11EdgeS000G031082P07AtanValue
    q11EdgeS000G031082P07AtanMagnitude_exact q11EdgeS000G031082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P07AtanArgument = N3.frac (800409597952086879803) (34586011693750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34586011693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34586011693749999999 rfl
  have hInt7 : (0 : Int) * 34586011693750000000 ≤ (800409597952086879803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800409597952086879803 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G031082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082P07AtanPositive.lo = N3.frac (4504926475781385158069779836586857174709725951400161040041854890176094013760787575983384231848457273430478069209765927487845098325744706394521800782815626345070866240130374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d9568f9f2bd43d6
  have hBridge10 : q11EdgeS000G031082P07AtanPositive.hi = N3.frac (4504926475784067256606671394309108400641478020495085498303783317321183739121078580919806877466747258414819534257728332117309937663400856900698887095317962785331820005254374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e9651f1290b0321
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1679628035186 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4504926475781385158069779836586857174709725951400161040041854890176094013760787575983384231848457273430478069209765927487845098325744706394521800782815626345070866240130374307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2754008401513084710894653456127452322706869941118160916311558950777525915119700148544619747646137891986405831649289478871458905238076351455921468653309671360112748749737951232 rfl
  have hInt13 : (4504926475781385158069779836586857174709725951400161040041854890176094013760787575983384231848457273430478069209765927487845098325744706394521800782815626345070866240130374307 : Int) * 1099511627776 < ((1679628035186 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 194989197140549499800229141744531753525102878162036152533938242740281022061271157949718278530269163190827982081229389100744921184111799145822201851959167039887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G031082P07AtanPositive.lo) = N3.frac (1679628035186) 1099511627776 := root129_rdn_cert (1679628035186 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1679628035188 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4504926475784067256606671394309108400641478020495085498303783317321183739121078580919806877466747258414819534257728332117309937663400856900698887095317962785331820005254374749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2754009331012715118584479177687728020691311285165860546571090213726069888635643316124697069201612943106925444112814242803886814440702715226471157382563489465878453218101428223 rfl
  have hInt17 : (4504926475784067256606671394309108400641478020495085498303783317321183739121078580919806877466747258414819534257728332117309937663400856900698887095317962785331820005254374749 : Int) * 1099511627776 ≤ (1679628035188 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 194988267640919092110403420184256055540661534114336522274406979791737048545327990369640956974794112070308369617704625168317011981485435375272513122705348934121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G031082P07AtanPositive.hi) = N3.frac (1679628035188) 1099511627776 := root129_rup_cert (1679628035188 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G031082P07AtanValue.lo = N3.frac (839814017593) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G031082P07AtanValue.hi = N3.frac (419907008797) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1679628035186 : Int) * 549755813888 = (839814017593 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G031082P07AtanPositive.lo) = q11EdgeS000G031082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1679628035188 : Int) * 274877906944 = (419907008797 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G031082P07AtanPositive.hi) = q11EdgeS000G031082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G031082P07 : EV := ⟨⟨((-482885126653 : Rat) / 549755813888), ((-120721281663 : Rat) / 137438953472)⟩, ⟨((544743956011 : Rat) / 2199023255552), ((544743956013 : Rat) / 2199023255552)⟩, ⟨((839814017593 : Rat) / 549755813888), ((419907008797 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G031082P07AtU_exact : edge q11EdgeS000G031082P07U q11EdgeS000G031082Y = q11EdgeS000G031082P07 := by
  refine q11Edge082_exact q11EdgeS000G031082P07U q11EdgeS000G031082Y q11EdgeS000G031082P07LogArgument q11EdgeS000G031082P07AtanArgument q11EdgeS000G031082P07LogValue q11EdgeS000G031082P07AtanValue q11EdgeS000G031082P07
    q11EdgeS000G031082P07LogArgument_exact q11EdgeS000G031082P07AtanArgument_exact q11EdgeS000G031082P07LogValue_exact q11EdgeS000G031082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P07U = N3.frac (800409597952086879803) (625364963964800125625) := rfl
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
  have hInt17 : 0 < (625364963964800125625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625364963964800125624 rfl
  have hInt18 : (0 : Int) * 625364963964800125625 ≤ (800409597952086879803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800409597952086879803 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G031082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000583942343680201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000583942343680200 rfl
  have hInt22 : (0 : Int) * 1000583942343680201 ≤ (55337618710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55337618710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G031082P07LogValue.lo = N3.frac (544743956011) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G031082P07LogValue.hi = N3.frac (544743956013) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (544743956011 : Int) * (2199023255552 : Int) = (544743956011 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P07LogValue.lo) = N3.frac (544743956011) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (544743956013 : Int) * (2199023255552 : Int) = (544743956013 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P07LogValue.hi) = N3.frac (544743956013) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G031082P07AtanValue.lo = N3.frac (839814017593) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G031082P07AtanValue.hi = N3.frac (419907008797) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((544743956011 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654279299541 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1654279299541) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625364963964800125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1375192098966033937784866078720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (800409597952086879803 : Int) * (-1654279299541 : Int) * (1375192098966033937784866078720000 : Int) = (-1324101029046071711599683100070423 : Int) * 625364963964800125625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1324101029046071711599683100070423) (1375192098966033937784866078720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4297475309268856055577706496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (55337618710000000 : Int) * (839814017593 : Int) * (4297475309268856055577706496 : Int) = (363072717913083327851796875 : Int) * 1000583942343680201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G031082Y * q11EdgeS000G031082P07AtanValue.lo) = N3.frac (363072717913083327851796875) (4297475309268856055577706496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1375192098966033937784866078720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4297475309268856055577706496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1375192098966033937784866078720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1324101029046071711599683100070423 : Int) * 4297475309268856055577706496 + (363072717913083327851796875 : Int) * 1375192098966033937784866078720000) * (1375192098966033937784866078720000 : Int) = (-1207917759313885046687108100070423 : Int) * 1375192098966033937784866078720000 * 4297475309268856055577706496 := rfl
  have hBridge57 : ((q11EdgeS000G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P07AtanValue.lo)) = N3.frac (-1207917759313885046687108100070423) (1375192098966033937784866078720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((544743956013 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654279299539 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1654279299539) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625364963964800125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1375192098966033937784866078720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (800409597952086879803 : Int) * (-1654279299539 : Int) * (1375192098966033937784866078720000 : Int) = (-1324101029044470892403778926310817 : Int) * 625364963964800125625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1324101029044470892403778926310817) (1375192098966033937784866078720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148737654634428027788853248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (55337618710000000 : Int) * (419907008797 : Int) * (2148737654634428027788853248 : Int) = (181536358956757826498984375 : Int) * 1000583942343680201 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G031082Y * q11EdgeS000G031082P07AtanValue.hi) = N3.frac (181536358956757826498984375) (2148737654634428027788853248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1375192098966033937784866078720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148737654634428027788853248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1375192098966033937784866078720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1324101029044470892403778926310817 : Int) * 2148737654634428027788853248 + (181536358956757826498984375 : Int) * 1375192098966033937784866078720000) * (1375192098966033937784866078720000 : Int) = (-1207917759312145883444428926310817 : Int) * 1375192098966033937784866078720000 * 2148737654634428027788853248 := rfl
  have hBridge77 : ((q11EdgeS000G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P07AtanValue.hi)) = N3.frac (-1207917759312145883444428926310817) (1375192098966033937784866078720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1375192098966033937784866078720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-965770253306 : Int) * 1375192098966033937784866078720000 ≤ (-1207917759313885046687108100070423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88084183194774116195843285450752 rfl
  have hInt80 : (-1207917759313885046687108100070423 : Int) * 1099511627776 < ((-965770253306 : Int)+1) * 1375192098966033937784866078720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287107915771259821589022793269247 rfl
  have hBridge81 : (rdn ((q11EdgeS000G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P07AtanValue.lo))) = N3.frac (-965770253306) 1099511627776 := root129_rdn_cert (-965770253306 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1375192098966033937784866078720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-965770253304 : Int)-1) * 1375192098966033937784866078720000 < (-1207917759312145883444428926310817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625122292155105034170115983147007 rfl
  have hInt84 : (-1207917759312145883444428926310817 : Int) * 1099511627776 ≤ (-965770253304 : Int) * 1375192098966033937784866078720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 750069806810928903614750095572992 rfl
  have hBridge85 : (rup ((q11EdgeS000G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P07AtanValue.hi))) = N3.frac (-965770253304) 1099511627776 := root129_rup_cert (-965770253304 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G031082P07.g.lo = N3.frac (-482885126653) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-965770253306 : Int) * 549755813888 = (-482885126653 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P07AtanValue.lo))) = q11EdgeS000G031082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G031082P07.g.hi = N3.frac (-120721281663) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-965770253304 : Int) * 137438953472 = (-120721281663 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P07AtanValue.hi))) = q11EdgeS000G031082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G031082P07.l.lo = N3.frac (544743956011) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (544743956011 : Int) * 2199023255552 = (544743956011 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P07LogValue.lo) = q11EdgeS000G031082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G031082P07.l.hi = N3.frac (544743956013) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (544743956013 : Int) * 2199023255552 = (544743956013 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P07LogValue.hi) = q11EdgeS000G031082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G031082P07.a.lo = N3.frac (839814017593) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (839814017593 : Int) * 549755813888 = (839814017593 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G031082P07AtanValue.lo = q11EdgeS000G031082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G031082P07.a.hi = N3.frac (419907008797) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (419907008797 : Int) * 274877906944 = (419907008797 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G031082P07AtanValue.hi = q11EdgeS000G031082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G031082P07_exact : edge (q11EdgeS000G031082X - pinnedEdge 7) q11EdgeS000G031082Y = q11EdgeS000G031082P07 := by
  rw [q11EdgeS000G031082P07U_exact]
  exact q11EdgeS000G031082P07AtU_exact

end Li2Lean.P0.Q11Data
end
