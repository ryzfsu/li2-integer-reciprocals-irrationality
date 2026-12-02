/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G007.Coordinates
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
def q11EdgeS000G007082F01U : Rat := ((19532223332189606591669 : Rat) / 5000165455763525405000)
def q11EdgeS000G007082F01LogArgument : Rat := ((381512086631379576693234927901820334900205561 : Rat) / 25001654585010863733774739594080414025000000)
def q11EdgeS000G007082F01AtanArgument : Rat := ((19532223332189606591669 : Rat) / 65866021950000000000)
theorem q11EdgeS000G007082F01U_exact : q11EdgeS000G007082X + frequencyEdge 1 = q11EdgeS000G007082F01U := by
  have hBridge1 : q11EdgeS000G007082X = N3.frac (12031975148544318484169) (5000165455763525405000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031975148544318484169 : Int) * 2 + (3 : Int) * 5000165455763525405000) * (5000165455763525405000 : Int) = (19532223332189606591669 : Int) * 5000165455763525405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G007082X + frequencyEdge 1) = N3.frac (19532223332189606591669) (5000165455763525405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G007082F01U = N3.frac (19532223332189606591669) (5000165455763525405000) := rfl
  have hInt9 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19532223332189606591669 : Int) * 5000165455763525405000 = (19532223332189606591669 : Int) * 5000165455763525405000 := rfl
  have hBridge12 : (q11EdgeS000G007082X + frequencyEdge 1) = q11EdgeS000G007082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G007082F01LogArgument_exact : q11EdgeS000G007082F01U ^ 2 + q11EdgeS000G007082Y ^ 2 = q11EdgeS000G007082F01LogArgument := by
  have hBridge1 : q11EdgeS000G007082F01U = N3.frac (19532223332189606591669) (5000165455763525405000) := rfl
  have hInt2 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19532223332189606591669 : Int) * (19532223332189606591669 : Int) * (25001654585010863733774739594080414025000000 : Int) = (381507748298532058811432427901820334900205561 : Int) * 5000165455763525405000 * 5000165455763525405000 := rfl
  have hBridge6 : (q11EdgeS000G007082F01U * q11EdgeS000G007082F01U) = N3.frac (381507748298532058811432427901820334900205561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F01U ^ 2) = (q11EdgeS000G007082F01U * q11EdgeS000G007082F01U) := pow_two q11EdgeS000G007082F01U
  have hBridge8 : (q11EdgeS000G007082F01U ^ 2) = N3.frac (381507748298532058811432427901820334900205561) (25001654585010863733774739594080414025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt10 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000066183400434549350989583763216561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13173204390000000 : Int) * (13173204390000000 : Int) * (1000066183400434549350989583763216561 : Int) = (173533313900715272100000000000000 : Int) * 1000033091152705081 * 1000033091152705081 := rfl
  have hBridge14 : (q11EdgeS000G007082Y * q11EdgeS000G007082Y) = N3.frac (173533313900715272100000000000000) (1000066183400434549350989583763216561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G007082Y ^ 2) = (q11EdgeS000G007082Y * q11EdgeS000G007082Y) := pow_two q11EdgeS000G007082Y
  have hBridge16 : (q11EdgeS000G007082Y ^ 2) = N3.frac (173533313900715272100000000000000) (1000066183400434549350989583763216561) := hBridge15.trans hBridge14
  have hInt17 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000066183400434549350989583763216561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((381507748298532058811432427901820334900205561 : Int) * 1000066183400434549350989583763216561 + (173533313900715272100000000000000 : Int) * 25001654585010863733774739594080414025000000) * (25001654585010863733774739594080414025000000 : Int) = (381512086631379576693234927901820334900205561 : Int) * 25001654585010863733774739594080414025000000 * 1000066183400434549350989583763216561 := rfl
  have hBridge21 : ((q11EdgeS000G007082F01U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = N3.frac (381512086631379576693234927901820334900205561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G007082F01LogArgument = N3.frac (381512086631379576693234927901820334900205561) (25001654585010863733774739594080414025000000) := rfl
  have hInt23 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381512086631379576693234927901820334900205561 : Int) * 25001654585010863733774739594080414025000000 = (381512086631379576693234927901820334900205561 : Int) * 25001654585010863733774739594080414025000000 := rfl
  have hBridge26 : ((q11EdgeS000G007082F01U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = q11EdgeS000G007082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G007082F01AtanArgument_exact : q11EdgeS000G007082F01U / q11EdgeS000G007082Y = q11EdgeS000G007082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G007082F01U = N3.frac (19532223332189606591669) (5000165455763525405000) := rfl
  have hBridge2 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13173204390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19532223332189606591669 : Int) * 1000033091152705081 * (65866021950000000000 : Int) = (19532223332189606591669 : Int) * 5000165455763525405000 * (13173204390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G007082F01U / q11EdgeS000G007082Y) = N3.frac (19532223332189606591669) (65866021950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G007082F01AtanArgument = N3.frac (19532223332189606591669) (65866021950000000000) := rfl
  have hInt10 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19532223332189606591669 : Int) * 65866021950000000000 = (19532223332189606591669 : Int) * 65866021950000000000 := rfl
  have hBridge13 : (q11EdgeS000G007082F01U / q11EdgeS000G007082Y) = q11EdgeS000G007082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G007082F01LogK : Int := 4
def q11EdgeS000G007082F01LogDown : Rat := ((131077879629 : Rat) / 137438953472)
def q11EdgeS000G007082F01LogUp : Rat := ((1048623037033 : Rat) / 1099511627776)
def q11EdgeS000G007082F01LogY : Rat := ((-6361073843 : Rat) / 268516833101)
theorem q11EdgeS000G007082F01LogK_exact : logRed q11EdgeS000G007082F01LogArgument = q11EdgeS000G007082F01LogK := by
  have hBridge1 : q11EdgeS000G007082F01LogArgument = N3.frac (381512086631379576693234927901820334900205561) (25001654585010863733774739594080414025000000) := rfl
  have hInt2 : (25001654585010863733774739594080414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9959311758693670124358777451612978776547959 : Int) * 381512086631379576693234927901820334900205561 + (151973854272413377676716932916355948391761323 : Int) * 25001654585010863733774739594080414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G007082F01LogArgument.num = (381512086631379576693234927901820334900205561 : Int) ∧ q11EdgeS000G007082F01LogArgument.den = (25001654585010863733774739594080414025000000 : Nat) := N3.canonical hInt2 (-9959311758693670124358777451612978776547959) (151973854272413377676716932916355948391761323) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 381512086631379576693234927901820334900205561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (381512086631379576693234927901820334900205561 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 381512086631379576693234927901820334900205561 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25001654585010863733774739594080414025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25001654585010863733774739594080414025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25001654585010863733774739594080414025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400026473360173819740395833505286624400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (381512086631379576693234927901820334900205561 : Int) * 1 * (400026473360173819740395833505286624400000000 : Int) = (381512086631379576693234927901820334900205561 : Int) * 25001654585010863733774739594080414025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G007082F01LogArgument / pow2z (4 : Int)) = N3.frac (381512086631379576693234927901820334900205561) (400026473360173819740395833505286624400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (400026473360173819740395833505286624400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400026473360173819740395833505286624399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (381512086631379576693234927901820334900205561 : Int) * 3 ≤ (4 : Int) * 400026473360173819740395833505286624400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 455569633546556548881878550315685492899383317 rfl
  have hBridge42 : (q11EdgeS000G007082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (400026473360173819740395833505286624400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400026473360173819740395833505286624399999999 rfl
  have hInt45 : (2 : Int) * 400026473360173819740395833505286624400000000 ≤ (381512086631379576693234927901820334900205561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344483313173791090598913116694887755900616683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G007082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G007082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G007082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 381512086631379576693234927901820334900205561 : Int) - (Nat.log2 25001654585010863733774739594080414025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G007082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G007082F01LogDown_exact : rdn (q11EdgeS000G007082F01LogArgument / pow2z q11EdgeS000G007082F01LogK) = q11EdgeS000G007082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G007082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G007082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F01LogArgument = N3.frac (381512086631379576693234927901820334900205561) (25001654585010863733774739594080414025000000) := rfl
  have hInt10 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400026473360173819740395833505286624400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381512086631379576693234927901820334900205561 : Int) * 1 * (400026473360173819740395833505286624400000000 : Int) = (381512086631379576693234927901820334900205561 : Int) * 25001654585010863733774739594080414025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F01LogArgument / pow2z q11EdgeS000G007082F01LogK) = N3.frac (381512086631379576693234927901820334900205561) (400026473360173819740395833505286624400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400026473360173819740395833505286624400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048623037032 : Int) * 400026473360173819740395833505286624400000000 ≤ (381512086631379576693234927901820334900205561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140573998910574240355794433647004111317262336 rfl
  have hInt18 : (381512086631379576693234927901820334900205561 : Int) * 1099511627776 < ((1048623037032 : Int)+1) * 400026473360173819740395833505286624400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259452474449599579384601399858282513082737663 rfl
  have hBridge19 : (rdn (q11EdgeS000G007082F01LogArgument / pow2z q11EdgeS000G007082F01LogK)) = N3.frac (1048623037032) 1099511627776 := root129_rdn_cert (1048623037032 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082F01LogDown = N3.frac (131077879629) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048623037032 : Int) * 137438953472 = (131077879629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G007082F01LogArgument / pow2z q11EdgeS000G007082F01LogK)) = q11EdgeS000G007082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082F01LogUp_exact : rup (q11EdgeS000G007082F01LogArgument / pow2z q11EdgeS000G007082F01LogK) = q11EdgeS000G007082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G007082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G007082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F01LogArgument = N3.frac (381512086631379576693234927901820334900205561) (25001654585010863733774739594080414025000000) := rfl
  have hInt10 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400026473360173819740395833505286624400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381512086631379576693234927901820334900205561 : Int) * 1 * (400026473360173819740395833505286624400000000 : Int) = (381512086631379576693234927901820334900205561 : Int) * 25001654585010863733774739594080414025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F01LogArgument / pow2z q11EdgeS000G007082F01LogK) = N3.frac (381512086631379576693234927901820334900205561) (400026473360173819740395833505286624400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400026473360173819740395833505286624400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048623037033 : Int)-1) * 400026473360173819740395833505286624400000000 < (381512086631379576693234927901820334900205561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140573998910574240355794433647004111317262335 rfl
  have hInt18 : (381512086631379576693234927901820334900205561 : Int) * 1099511627776 ≤ (1048623037033 : Int) * 400026473360173819740395833505286624400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 259452474449599579384601399858282513082737664 rfl
  have hBridge19 : (rup (q11EdgeS000G007082F01LogArgument / pow2z q11EdgeS000G007082F01LogK)) = N3.frac (1048623037033) 1099511627776 := root129_rup_cert (1048623037033 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082F01LogUp = N3.frac (1048623037033) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048623037033 : Int) * 1099511627776 = (1048623037033 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G007082F01LogArgument / pow2z q11EdgeS000G007082F01LogK)) = q11EdgeS000G007082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082F01LogY_exact : logCoordinate q11EdgeS000G007082F01LogDown = q11EdgeS000G007082F01LogY := by
  have hBridge1 : q11EdgeS000G007082F01LogDown = N3.frac (131077879629) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((131077879629 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-6361073843 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G007082F01LogDown - (1 : Rat)) = N3.frac (-6361073843) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((131077879629 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (268516833101 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G007082F01LogDown + (1 : Rat)) = N3.frac (268516833101) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-6361073843 : Int) * 137438953472 * (268516833101 : Int) = (-6361073843 : Int) * 137438953472 * (268516833101 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G007082F01LogDown - (1 : Rat)) / (q11EdgeS000G007082F01LogDown + (1 : Rat))) = N3.frac (-6361073843) (268516833101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G007082F01LogDown = ((q11EdgeS000G007082F01LogDown - (1 : Rat)) / (q11EdgeS000G007082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G007082F01LogDown = N3.frac (-6361073843) (268516833101) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G007082F01LogY = N3.frac (-6361073843) (268516833101) := rfl
  have hInt23 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-6361073843 : Int) * 268516833101 = (-6361073843 : Int) * 268516833101 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G007082F01LogDown = q11EdgeS000G007082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G007082F01LogH0 : Rat := ((6753045335860412838917381769055101982996160939072782532465898760179932609048875174636630577707232162569110843738337228 : Rat) / 6751781876550572372257068512860191376739566011374593704442028936733368116009893282490743388123287059215447072056168465)
def q11EdgeS000G007082F01LogH1 : Rat := ((31224851784639859005113474743717278935818978276780659309727700588649513416162590613692767198787 : Rat) / 93643011221036485540502795711941233127355266236355837926279562634171928256381939264802535735465)
def q11EdgeS000G007082F01LogH2 : Rat := ((259858223180896330717605509612207264750565099332273046647561504703849568 : Rat) / 1298770267001454019673439998540526746707210419959791580062748009089902465)
def q11EdgeS000G007082F01LogH3 : Rat := ((514885748122230031262022333308926209865340163935 : Rat) / 3602627007509333722242629410936062933022239733893)
def q11EdgeS000G007082F01LogH4 : Rat := ((793478355588418071136052 : Rat) / 7138027676200438638343899)
def q11EdgeS000G007082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082F01LogP1 : Rat := ((40463260436098788649 : Rat) / 72101289658590289276201)
def q11EdgeS000G007082F01LogP2 : Rat := ((1637275445119557531761224941125171245201 : Rat) / 5198595970431938993135107375088113900464992401)
def q11EdgeS000G007082F01LogP3 : Rat := ((66249502741502225794004021291167036972185338374843054523449 : Rat) / 374825473882093512171266954845750864850565777766173616179725255148601)
def q11EdgeS000G007082F01LogP4 : Rat := ((2680670883191445247049216401852463412947897861937874745963723356907168865530401 : Rat) / 27025400063791193518182625025091264971819701655513950339474621250843269338061165732987744801)
def q11EdgeS000G007082F01LogP5 : Rat := ((108468684090042403733550923462192523251119851644206849435448309166875927714825882969155446983218249 : Rat) / 1948566198138693325326715299526750758077796828679536422638392189533439571720026921353749895562276207565785590781001)
def q11EdgeS000G007082F01LogP6 : Rat := ((4388996613496310931314192850536548919583580387679103777242596127567421198796040029424163112498705505993359820490855601 : Rat) / 140494135870935965637741750933297503323744751065920128009861800602454795793939191988761292824445064996431073335707658360661730258592257201)
theorem q11EdgeS000G007082F01LogH6_exact : hsum (q11EdgeS000G007082F01LogY ^ 2) 6 0 = q11EdgeS000G007082F01LogH6 := by
  have hBridge1 : q11EdgeS000G007082F01LogY = N3.frac (-6361073843) (268516833101) := rfl
  have hInt2 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6361073843 : Int) * (-6361073843 : Int) * (72101289658590289276201 : Int) = (40463260436098788649 : Int) * 268516833101 * 268516833101 := rfl
  have hBridge6 : (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) = N3.frac (40463260436098788649) (72101289658590289276201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F01LogY ^ 2) = (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) := pow_two q11EdgeS000G007082F01LogY
  have hBridge8 : (q11EdgeS000G007082F01LogY ^ 2) = N3.frac (40463260436098788649) (72101289658590289276201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G007082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G007082F01LogH5_exact : hsum (q11EdgeS000G007082F01LogY ^ 2) 5 1 = q11EdgeS000G007082F01LogH5 := by
  have hBridge1 : q11EdgeS000G007082F01LogY = N3.frac (-6361073843) (268516833101) := rfl
  have hInt2 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6361073843 : Int) * (-6361073843 : Int) * (72101289658590289276201 : Int) = (40463260436098788649 : Int) * 268516833101 * 268516833101 := rfl
  have hBridge6 : (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) = N3.frac (40463260436098788649) (72101289658590289276201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F01LogY ^ 2) = (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) := pow_two q11EdgeS000G007082F01LogY
  have hBridge8 : (q11EdgeS000G007082F01LogY ^ 2) = N3.frac (40463260436098788649) (72101289658590289276201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40463260436098788649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 72101289658590289276201 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G007082F01LogY ^ 2) * q11EdgeS000G007082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082F01LogY ^ 2) * q11EdgeS000G007082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082F01LogY ^ 2) * q11EdgeS000G007082F01LogH6)) = q11EdgeS000G007082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F01LogY ^ 2) 5 0 q11EdgeS000G007082F01LogH6 q11EdgeS000G007082F01LogH5 q11EdgeS000G007082F01LogH6_exact hBridge32
theorem q11EdgeS000G007082F01LogH4_exact : hsum (q11EdgeS000G007082F01LogY ^ 2) 4 2 = q11EdgeS000G007082F01LogH4 := by
  have hBridge1 : q11EdgeS000G007082F01LogY = N3.frac (-6361073843) (268516833101) := rfl
  have hInt2 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6361073843 : Int) * (-6361073843 : Int) * (72101289658590289276201 : Int) = (40463260436098788649 : Int) * 268516833101 * 268516833101 := rfl
  have hBridge6 : (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) = N3.frac (40463260436098788649) (72101289658590289276201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F01LogY ^ 2) = (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) := pow_two q11EdgeS000G007082F01LogY
  have hBridge8 : (q11EdgeS000G007082F01LogY ^ 2) = N3.frac (40463260436098788649) (72101289658590289276201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F01LogH4 = N3.frac (793478355588418071136052) (7138027676200438638343899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (793114186244493182038211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40463260436098788649 : Int) * (1 : Int) * (793114186244493182038211 : Int) = (40463260436098788649 : Int) * 72101289658590289276201 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G007082F01LogY ^ 2) * q11EdgeS000G007082F01LogH5) = N3.frac (40463260436098788649) (793114186244493182038211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (793114186244493182038211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7138027676200438638343899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 793114186244493182038211 + (40463260436098788649 : Int) * 9) * (7138027676200438638343899 : Int) = (793478355588418071136052 : Int) * 9 * 793114186244493182038211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082F01LogY ^ 2) * q11EdgeS000G007082F01LogH5)) = N3.frac (793478355588418071136052) (7138027676200438638343899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7138027676200438638343899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7138027676200438638343899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (793478355588418071136052 : Int) * 7138027676200438638343899 = (793478355588418071136052 : Int) * 7138027676200438638343899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082F01LogY ^ 2) * q11EdgeS000G007082F01LogH5)) = q11EdgeS000G007082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F01LogY ^ 2) 4 1 q11EdgeS000G007082F01LogH5 q11EdgeS000G007082F01LogH4 q11EdgeS000G007082F01LogH5_exact hBridge32
theorem q11EdgeS000G007082F01LogH3_exact : hsum (q11EdgeS000G007082F01LogY ^ 2) 3 3 = q11EdgeS000G007082F01LogH3 := by
  have hBridge1 : q11EdgeS000G007082F01LogY = N3.frac (-6361073843) (268516833101) := rfl
  have hInt2 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6361073843 : Int) * (-6361073843 : Int) * (72101289658590289276201 : Int) = (40463260436098788649 : Int) * 268516833101 * 268516833101 := rfl
  have hBridge6 : (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) = N3.frac (40463260436098788649) (72101289658590289276201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F01LogY ^ 2) = (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) := pow_two q11EdgeS000G007082F01LogY
  have hBridge8 : (q11EdgeS000G007082F01LogY ^ 2) = N3.frac (40463260436098788649) (72101289658590289276201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F01LogH3 = N3.frac (514885748122230031262022333308926209865340163935) (3602627007509333722242629410936062933022239733893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F01LogH4 = N3.frac (793478355588418071136052) (7138027676200438638343899) := rfl
  have hInt19 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7138027676200438638343899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (514661001072761960320375630133723276146034247699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40463260436098788649 : Int) * (793478355588418071136052 : Int) * (514661001072761960320375630133723276146034247699 : Int) = (32106721352581563092386167886133388472273748 : Int) * 72101289658590289276201 * 7138027676200438638343899 := rfl
  have hBridge23 : ((q11EdgeS000G007082F01LogY ^ 2) * q11EdgeS000G007082F01LogH4) = N3.frac (32106721352581563092386167886133388472273748) (514661001072761960320375630133723276146034247699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (514661001072761960320375630133723276146034247699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3602627007509333722242629410936062933022239733893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 514661001072761960320375630133723276146034247699 + (32106721352581563092386167886133388472273748 : Int) * 7) * (3602627007509333722242629410936062933022239733893 : Int) = (514885748122230031262022333308926209865340163935 : Int) * 7 * 514661001072761960320375630133723276146034247699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082F01LogY ^ 2) * q11EdgeS000G007082F01LogH4)) = N3.frac (514885748122230031262022333308926209865340163935) (3602627007509333722242629410936062933022239733893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3602627007509333722242629410936062933022239733893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3602627007509333722242629410936062933022239733893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (514885748122230031262022333308926209865340163935 : Int) * 3602627007509333722242629410936062933022239733893 = (514885748122230031262022333308926209865340163935 : Int) * 3602627007509333722242629410936062933022239733893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082F01LogY ^ 2) * q11EdgeS000G007082F01LogH4)) = q11EdgeS000G007082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F01LogY ^ 2) 3 2 q11EdgeS000G007082F01LogH4 q11EdgeS000G007082F01LogH3 q11EdgeS000G007082F01LogH4_exact hBridge32
theorem q11EdgeS000G007082F01LogH2_exact : hsum (q11EdgeS000G007082F01LogY ^ 2) 2 4 = q11EdgeS000G007082F01LogH2 := by
  have hBridge1 : q11EdgeS000G007082F01LogY = N3.frac (-6361073843) (268516833101) := rfl
  have hInt2 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6361073843 : Int) * (-6361073843 : Int) * (72101289658590289276201 : Int) = (40463260436098788649 : Int) * 268516833101 * 268516833101 := rfl
  have hBridge6 : (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) = N3.frac (40463260436098788649) (72101289658590289276201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F01LogY ^ 2) = (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) := pow_two q11EdgeS000G007082F01LogY
  have hBridge8 : (q11EdgeS000G007082F01LogY ^ 2) = N3.frac (40463260436098788649) (72101289658590289276201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F01LogH2 = N3.frac (259858223180896330717605509612207264750565099332273046647561504703849568) (1298770267001454019673439998540526746707210419959791580062748009089902465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F01LogH3 = N3.frac (514885748122230031262022333308926209865340163935) (3602627007509333722242629410936062933022239733893) := rfl
  have hInt19 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3602627007509333722242629410936062933022239733893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259754053400290803934687999708105349341442083991958316012549601817980493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40463260436098788649 : Int) * (514885748122230031262022333308926209865340163935 : Int) * (259754053400290803934687999708105349341442083991958316012549601817980493 : Int) = (20833956121105356583501980820383081824603068062946127002380577173815 : Int) * 72101289658590289276201 * 3602627007509333722242629410936062933022239733893 := rfl
  have hBridge23 : ((q11EdgeS000G007082F01LogY ^ 2) * q11EdgeS000G007082F01LogH3) = N3.frac (20833956121105356583501980820383081824603068062946127002380577173815) (259754053400290803934687999708105349341442083991958316012549601817980493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (259754053400290803934687999708105349341442083991958316012549601817980493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1298770267001454019673439998540526746707210419959791580062748009089902465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 259754053400290803934687999708105349341442083991958316012549601817980493 + (20833956121105356583501980820383081824603068062946127002380577173815 : Int) * 5) * (1298770267001454019673439998540526746707210419959791580062748009089902465 : Int) = (259858223180896330717605509612207264750565099332273046647561504703849568 : Int) * 5 * 259754053400290803934687999708105349341442083991958316012549601817980493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082F01LogY ^ 2) * q11EdgeS000G007082F01LogH3)) = N3.frac (259858223180896330717605509612207264750565099332273046647561504703849568) (1298770267001454019673439998540526746707210419959791580062748009089902465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1298770267001454019673439998540526746707210419959791580062748009089902465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1298770267001454019673439998540526746707210419959791580062748009089902465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (259858223180896330717605509612207264750565099332273046647561504703849568 : Int) * 1298770267001454019673439998540526746707210419959791580062748009089902465 = (259858223180896330717605509612207264750565099332273046647561504703849568 : Int) * 1298770267001454019673439998540526746707210419959791580062748009089902465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082F01LogY ^ 2) * q11EdgeS000G007082F01LogH3)) = q11EdgeS000G007082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F01LogY ^ 2) 2 3 q11EdgeS000G007082F01LogH3 q11EdgeS000G007082F01LogH2 q11EdgeS000G007082F01LogH3_exact hBridge32
theorem q11EdgeS000G007082F01LogH1_exact : hsum (q11EdgeS000G007082F01LogY ^ 2) 1 5 = q11EdgeS000G007082F01LogH1 := by
  have hBridge1 : q11EdgeS000G007082F01LogY = N3.frac (-6361073843) (268516833101) := rfl
  have hInt2 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6361073843 : Int) * (-6361073843 : Int) * (72101289658590289276201 : Int) = (40463260436098788649 : Int) * 268516833101 * 268516833101 := rfl
  have hBridge6 : (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) = N3.frac (40463260436098788649) (72101289658590289276201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F01LogY ^ 2) = (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) := pow_two q11EdgeS000G007082F01LogY
  have hBridge8 : (q11EdgeS000G007082F01LogY ^ 2) = N3.frac (40463260436098788649) (72101289658590289276201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F01LogH1 = N3.frac (31224851784639859005113474743717278935818978276780659309727700588649513416162590613692767198787) (93643011221036485540502795711941233127355266236355837926279562634171928256381939264802535735465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F01LogH2 = N3.frac (259858223180896330717605509612207264750565099332273046647561504703849568) (1298770267001454019673439998540526746707210419959791580062748009089902465) := rfl
  have hInt19 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1298770267001454019673439998540526746707210419959791580062748009089902465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93643011221036485540502795711941233127355266236355837926279562634171928256381939264802535735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40463260436098788649 : Int) * (259858223180896330717605509612207264750565099332273046647561504703849568 : Int) * (93643011221036485540502795711941233127355266236355837926279562634171928256381939264802535735465 : Int) = (10514710961030491612542839736867893367222864662046667634513043925537330701944192091921953632 : Int) * 72101289658590289276201 * 1298770267001454019673439998540526746707210419959791580062748009089902465 := rfl
  have hBridge23 : ((q11EdgeS000G007082F01LogY ^ 2) * q11EdgeS000G007082F01LogH2) = N3.frac (10514710961030491612542839736867893367222864662046667634513043925537330701944192091921953632) (93643011221036485540502795711941233127355266236355837926279562634171928256381939264802535735465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93643011221036485540502795711941233127355266236355837926279562634171928256381939264802535735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93643011221036485540502795711941233127355266236355837926279562634171928256381939264802535735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 93643011221036485540502795711941233127355266236355837926279562634171928256381939264802535735465 + (10514710961030491612542839736867893367222864662046667634513043925537330701944192091921953632 : Int) * 3) * (93643011221036485540502795711941233127355266236355837926279562634171928256381939264802535735465 : Int) = (31224851784639859005113474743717278935818978276780659309727700588649513416162590613692767198787 : Int) * 3 * 93643011221036485540502795711941233127355266236355837926279562634171928256381939264802535735465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082F01LogY ^ 2) * q11EdgeS000G007082F01LogH2)) = N3.frac (31224851784639859005113474743717278935818978276780659309727700588649513416162590613692767198787) (93643011221036485540502795711941233127355266236355837926279562634171928256381939264802535735465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93643011221036485540502795711941233127355266236355837926279562634171928256381939264802535735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93643011221036485540502795711941233127355266236355837926279562634171928256381939264802535735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31224851784639859005113474743717278935818978276780659309727700588649513416162590613692767198787 : Int) * 93643011221036485540502795711941233127355266236355837926279562634171928256381939264802535735465 = (31224851784639859005113474743717278935818978276780659309727700588649513416162590613692767198787 : Int) * 93643011221036485540502795711941233127355266236355837926279562634171928256381939264802535735465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082F01LogY ^ 2) * q11EdgeS000G007082F01LogH2)) = q11EdgeS000G007082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F01LogY ^ 2) 1 4 q11EdgeS000G007082F01LogH2 q11EdgeS000G007082F01LogH1 q11EdgeS000G007082F01LogH2_exact hBridge32
theorem q11EdgeS000G007082F01LogH0_exact : hsum (q11EdgeS000G007082F01LogY ^ 2) 0 6 = q11EdgeS000G007082F01LogH0 := by
  have hBridge1 : q11EdgeS000G007082F01LogY = N3.frac (-6361073843) (268516833101) := rfl
  have hInt2 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6361073843 : Int) * (-6361073843 : Int) * (72101289658590289276201 : Int) = (40463260436098788649 : Int) * 268516833101 * 268516833101 := rfl
  have hBridge6 : (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) = N3.frac (40463260436098788649) (72101289658590289276201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F01LogY ^ 2) = (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) := pow_two q11EdgeS000G007082F01LogY
  have hBridge8 : (q11EdgeS000G007082F01LogY ^ 2) = N3.frac (40463260436098788649) (72101289658590289276201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F01LogH0 = N3.frac (6753045335860412838917381769055101982996160939072782532465898760179932609048875174636630577707232162569110843738337228) (6751781876550572372257068512860191376739566011374593704442028936733368116009893282490743388123287059215447072056168465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F01LogH1 = N3.frac (31224851784639859005113474743717278935818978276780659309727700588649513416162590613692767198787) (93643011221036485540502795711941233127355266236355837926279562634171928256381939264802535735465) := rfl
  have hInt19 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93643011221036485540502795711941233127355266236355837926279562634171928256381939264802535735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6751781876550572372257068512860191376739566011374593704442028936733368116009893282490743388123287059215447072056168465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40463260436098788649 : Int) * (31224851784639859005113474743717278935818978276780659309727700588649513416162590613692767198787 : Int) * (6751781876550572372257068512860191376739566011374593704442028936733368116009893282490743388123287059215447072056168465 : Int) = (1263459309840466660313256194910606256594927698188828023869823446564493038981892145887189583945103353663771682168763 : Int) * 72101289658590289276201 * 93643011221036485540502795711941233127355266236355837926279562634171928256381939264802535735465 := rfl
  have hBridge23 : ((q11EdgeS000G007082F01LogY ^ 2) * q11EdgeS000G007082F01LogH1) = N3.frac (1263459309840466660313256194910606256594927698188828023869823446564493038981892145887189583945103353663771682168763) (6751781876550572372257068512860191376739566011374593704442028936733368116009893282490743388123287059215447072056168465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6751781876550572372257068512860191376739566011374593704442028936733368116009893282490743388123287059215447072056168465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6751781876550572372257068512860191376739566011374593704442028936733368116009893282490743388123287059215447072056168465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6751781876550572372257068512860191376739566011374593704442028936733368116009893282490743388123287059215447072056168465 + (1263459309840466660313256194910606256594927698188828023869823446564493038981892145887189583945103353663771682168763 : Int) * 1) * (6751781876550572372257068512860191376739566011374593704442028936733368116009893282490743388123287059215447072056168465 : Int) = (6753045335860412838917381769055101982996160939072782532465898760179932609048875174636630577707232162569110843738337228 : Int) * 1 * 6751781876550572372257068512860191376739566011374593704442028936733368116009893282490743388123287059215447072056168465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082F01LogY ^ 2) * q11EdgeS000G007082F01LogH1)) = N3.frac (6753045335860412838917381769055101982996160939072782532465898760179932609048875174636630577707232162569110843738337228) (6751781876550572372257068512860191376739566011374593704442028936733368116009893282490743388123287059215447072056168465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6751781876550572372257068512860191376739566011374593704442028936733368116009893282490743388123287059215447072056168465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6751781876550572372257068512860191376739566011374593704442028936733368116009893282490743388123287059215447072056168465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6753045335860412838917381769055101982996160939072782532465898760179932609048875174636630577707232162569110843738337228 : Int) * 6751781876550572372257068512860191376739566011374593704442028936733368116009893282490743388123287059215447072056168465 = (6753045335860412838917381769055101982996160939072782532465898760179932609048875174636630577707232162569110843738337228 : Int) * 6751781876550572372257068512860191376739566011374593704442028936733368116009893282490743388123287059215447072056168465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082F01LogY ^ 2) * q11EdgeS000G007082F01LogH1)) = q11EdgeS000G007082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F01LogY ^ 2) 0 5 q11EdgeS000G007082F01LogH1 q11EdgeS000G007082F01LogH0 q11EdgeS000G007082F01LogH1_exact hBridge32
theorem q11EdgeS000G007082F01LogP0_exact : (q11EdgeS000G007082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G007082F01LogP0 := by
  have hBridge1 : q11EdgeS000G007082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G007082F01LogP1_exact : (q11EdgeS000G007082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G007082F01LogP1 := by
  have hBridge1 : q11EdgeS000G007082F01LogP1 = N3.frac (40463260436098788649) (72101289658590289276201) := rfl
  have hBridge2 : q11EdgeS000G007082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082F01LogY = N3.frac (-6361073843) (268516833101) := rfl
  have hInt4 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6361073843 : Int) * (-6361073843 : Int) * (72101289658590289276201 : Int) = (40463260436098788649 : Int) * 268516833101 * 268516833101 := rfl
  have hBridge8 : (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) = N3.frac (40463260436098788649) (72101289658590289276201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F01LogY ^ 2) = (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) := pow_two q11EdgeS000G007082F01LogY
  have hBridge10 : (q11EdgeS000G007082F01LogY ^ 2) = N3.frac (40463260436098788649) (72101289658590289276201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40463260436098788649 : Int) * (72101289658590289276201 : Int) = (40463260436098788649 : Int) * 1 * 72101289658590289276201 := rfl
  have hBridge15 : (q11EdgeS000G007082F01LogP0 * (q11EdgeS000G007082F01LogY ^ 2)) = N3.frac (40463260436098788649) (72101289658590289276201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40463260436098788649 : Int) * 72101289658590289276201 = (40463260436098788649 : Int) * 72101289658590289276201 := rfl
  have hBridge19 : (q11EdgeS000G007082F01LogP0 * (q11EdgeS000G007082F01LogY ^ 2)) = q11EdgeS000G007082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F01LogY ^ 2) 0 q11EdgeS000G007082F01LogP0 q11EdgeS000G007082F01LogP1 q11EdgeS000G007082F01LogP0_exact hBridge19
theorem q11EdgeS000G007082F01LogP2_exact : (q11EdgeS000G007082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G007082F01LogP2 := by
  have hBridge1 : q11EdgeS000G007082F01LogP2 = N3.frac (1637275445119557531761224941125171245201) (5198595970431938993135107375088113900464992401) := rfl
  have hBridge2 : q11EdgeS000G007082F01LogP1 = N3.frac (40463260436098788649) (72101289658590289276201) := rfl
  have hBridge3 : q11EdgeS000G007082F01LogY = N3.frac (-6361073843) (268516833101) := rfl
  have hInt4 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6361073843 : Int) * (-6361073843 : Int) * (72101289658590289276201 : Int) = (40463260436098788649 : Int) * 268516833101 * 268516833101 := rfl
  have hBridge8 : (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) = N3.frac (40463260436098788649) (72101289658590289276201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F01LogY ^ 2) = (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) := pow_two q11EdgeS000G007082F01LogY
  have hBridge10 : (q11EdgeS000G007082F01LogY ^ 2) = N3.frac (40463260436098788649) (72101289658590289276201) := hBridge9.trans hBridge8
  have hInt11 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5198595970431938993135107375088113900464992401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40463260436098788649 : Int) * (40463260436098788649 : Int) * (5198595970431938993135107375088113900464992401 : Int) = (1637275445119557531761224941125171245201 : Int) * 72101289658590289276201 * 72101289658590289276201 := rfl
  have hBridge15 : (q11EdgeS000G007082F01LogP1 * (q11EdgeS000G007082F01LogY ^ 2)) = N3.frac (1637275445119557531761224941125171245201) (5198595970431938993135107375088113900464992401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5198595970431938993135107375088113900464992401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5198595970431938993135107375088113900464992401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1637275445119557531761224941125171245201 : Int) * 5198595970431938993135107375088113900464992401 = (1637275445119557531761224941125171245201 : Int) * 5198595970431938993135107375088113900464992401 := rfl
  have hBridge19 : (q11EdgeS000G007082F01LogP1 * (q11EdgeS000G007082F01LogY ^ 2)) = q11EdgeS000G007082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F01LogY ^ 2) 1 q11EdgeS000G007082F01LogP1 q11EdgeS000G007082F01LogP2 q11EdgeS000G007082F01LogP1_exact hBridge19
theorem q11EdgeS000G007082F01LogP3_exact : (q11EdgeS000G007082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G007082F01LogP3 := by
  have hBridge1 : q11EdgeS000G007082F01LogP3 = N3.frac (66249502741502225794004021291167036972185338374843054523449) (374825473882093512171266954845750864850565777766173616179725255148601) := rfl
  have hBridge2 : q11EdgeS000G007082F01LogP2 = N3.frac (1637275445119557531761224941125171245201) (5198595970431938993135107375088113900464992401) := rfl
  have hBridge3 : q11EdgeS000G007082F01LogY = N3.frac (-6361073843) (268516833101) := rfl
  have hInt4 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6361073843 : Int) * (-6361073843 : Int) * (72101289658590289276201 : Int) = (40463260436098788649 : Int) * 268516833101 * 268516833101 := rfl
  have hBridge8 : (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) = N3.frac (40463260436098788649) (72101289658590289276201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F01LogY ^ 2) = (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) := pow_two q11EdgeS000G007082F01LogY
  have hBridge10 : (q11EdgeS000G007082F01LogY ^ 2) = N3.frac (40463260436098788649) (72101289658590289276201) := hBridge9.trans hBridge8
  have hInt11 : (5198595970431938993135107375088113900464992401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (374825473882093512171266954845750864850565777766173616179725255148601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1637275445119557531761224941125171245201 : Int) * (40463260436098788649 : Int) * (374825473882093512171266954845750864850565777766173616179725255148601 : Int) = (66249502741502225794004021291167036972185338374843054523449 : Int) * 5198595970431938993135107375088113900464992401 * 72101289658590289276201 := rfl
  have hBridge15 : (q11EdgeS000G007082F01LogP2 * (q11EdgeS000G007082F01LogY ^ 2)) = N3.frac (66249502741502225794004021291167036972185338374843054523449) (374825473882093512171266954845750864850565777766173616179725255148601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (374825473882093512171266954845750864850565777766173616179725255148601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (374825473882093512171266954845750864850565777766173616179725255148601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66249502741502225794004021291167036972185338374843054523449 : Int) * 374825473882093512171266954845750864850565777766173616179725255148601 = (66249502741502225794004021291167036972185338374843054523449 : Int) * 374825473882093512171266954845750864850565777766173616179725255148601 := rfl
  have hBridge19 : (q11EdgeS000G007082F01LogP2 * (q11EdgeS000G007082F01LogY ^ 2)) = q11EdgeS000G007082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F01LogY ^ 2) 2 q11EdgeS000G007082F01LogP2 q11EdgeS000G007082F01LogP3 q11EdgeS000G007082F01LogP2_exact hBridge19
theorem q11EdgeS000G007082F01LogP4_exact : (q11EdgeS000G007082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G007082F01LogP4 := by
  have hBridge1 : q11EdgeS000G007082F01LogP4 = N3.frac (2680670883191445247049216401852463412947897861937874745963723356907168865530401) (27025400063791193518182625025091264971819701655513950339474621250843269338061165732987744801) := rfl
  have hBridge2 : q11EdgeS000G007082F01LogP3 = N3.frac (66249502741502225794004021291167036972185338374843054523449) (374825473882093512171266954845750864850565777766173616179725255148601) := rfl
  have hBridge3 : q11EdgeS000G007082F01LogY = N3.frac (-6361073843) (268516833101) := rfl
  have hInt4 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6361073843 : Int) * (-6361073843 : Int) * (72101289658590289276201 : Int) = (40463260436098788649 : Int) * 268516833101 * 268516833101 := rfl
  have hBridge8 : (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) = N3.frac (40463260436098788649) (72101289658590289276201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F01LogY ^ 2) = (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) := pow_two q11EdgeS000G007082F01LogY
  have hBridge10 : (q11EdgeS000G007082F01LogY ^ 2) = N3.frac (40463260436098788649) (72101289658590289276201) := hBridge9.trans hBridge8
  have hInt11 : (374825473882093512171266954845750864850565777766173616179725255148601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27025400063791193518182625025091264971819701655513950339474621250843269338061165732987744801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66249502741502225794004021291167036972185338374843054523449 : Int) * (40463260436098788649 : Int) * (27025400063791193518182625025091264971819701655513950339474621250843269338061165732987744801 : Int) = (2680670883191445247049216401852463412947897861937874745963723356907168865530401 : Int) * 374825473882093512171266954845750864850565777766173616179725255148601 * 72101289658590289276201 := rfl
  have hBridge15 : (q11EdgeS000G007082F01LogP3 * (q11EdgeS000G007082F01LogY ^ 2)) = N3.frac (2680670883191445247049216401852463412947897861937874745963723356907168865530401) (27025400063791193518182625025091264971819701655513950339474621250843269338061165732987744801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27025400063791193518182625025091264971819701655513950339474621250843269338061165732987744801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27025400063791193518182625025091264971819701655513950339474621250843269338061165732987744801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2680670883191445247049216401852463412947897861937874745963723356907168865530401 : Int) * 27025400063791193518182625025091264971819701655513950339474621250843269338061165732987744801 = (2680670883191445247049216401852463412947897861937874745963723356907168865530401 : Int) * 27025400063791193518182625025091264971819701655513950339474621250843269338061165732987744801 := rfl
  have hBridge19 : (q11EdgeS000G007082F01LogP3 * (q11EdgeS000G007082F01LogY ^ 2)) = q11EdgeS000G007082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F01LogY ^ 2) 3 q11EdgeS000G007082F01LogP3 q11EdgeS000G007082F01LogP4 q11EdgeS000G007082F01LogP3_exact hBridge19
theorem q11EdgeS000G007082F01LogP5_exact : (q11EdgeS000G007082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G007082F01LogP5 := by
  have hBridge1 : q11EdgeS000G007082F01LogP5 = N3.frac (108468684090042403733550923462192523251119851644206849435448309166875927714825882969155446983218249) (1948566198138693325326715299526750758077796828679536422638392189533439571720026921353749895562276207565785590781001) := rfl
  have hBridge2 : q11EdgeS000G007082F01LogP4 = N3.frac (2680670883191445247049216401852463412947897861937874745963723356907168865530401) (27025400063791193518182625025091264971819701655513950339474621250843269338061165732987744801) := rfl
  have hBridge3 : q11EdgeS000G007082F01LogY = N3.frac (-6361073843) (268516833101) := rfl
  have hInt4 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6361073843 : Int) * (-6361073843 : Int) * (72101289658590289276201 : Int) = (40463260436098788649 : Int) * 268516833101 * 268516833101 := rfl
  have hBridge8 : (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) = N3.frac (40463260436098788649) (72101289658590289276201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F01LogY ^ 2) = (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) := pow_two q11EdgeS000G007082F01LogY
  have hBridge10 : (q11EdgeS000G007082F01LogY ^ 2) = N3.frac (40463260436098788649) (72101289658590289276201) := hBridge9.trans hBridge8
  have hInt11 : (27025400063791193518182625025091264971819701655513950339474621250843269338061165732987744801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1948566198138693325326715299526750758077796828679536422638392189533439571720026921353749895562276207565785590781001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2680670883191445247049216401852463412947897861937874745963723356907168865530401 : Int) * (40463260436098788649 : Int) * (1948566198138693325326715299526750758077796828679536422638392189533439571720026921353749895562276207565785590781001 : Int) = (108468684090042403733550923462192523251119851644206849435448309166875927714825882969155446983218249 : Int) * 27025400063791193518182625025091264971819701655513950339474621250843269338061165732987744801 * 72101289658590289276201 := rfl
  have hBridge15 : (q11EdgeS000G007082F01LogP4 * (q11EdgeS000G007082F01LogY ^ 2)) = N3.frac (108468684090042403733550923462192523251119851644206849435448309166875927714825882969155446983218249) (1948566198138693325326715299526750758077796828679536422638392189533439571720026921353749895562276207565785590781001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1948566198138693325326715299526750758077796828679536422638392189533439571720026921353749895562276207565785590781001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1948566198138693325326715299526750758077796828679536422638392189533439571720026921353749895562276207565785590781001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108468684090042403733550923462192523251119851644206849435448309166875927714825882969155446983218249 : Int) * 1948566198138693325326715299526750758077796828679536422638392189533439571720026921353749895562276207565785590781001 = (108468684090042403733550923462192523251119851644206849435448309166875927714825882969155446983218249 : Int) * 1948566198138693325326715299526750758077796828679536422638392189533439571720026921353749895562276207565785590781001 := rfl
  have hBridge19 : (q11EdgeS000G007082F01LogP4 * (q11EdgeS000G007082F01LogY ^ 2)) = q11EdgeS000G007082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F01LogY ^ 2) 4 q11EdgeS000G007082F01LogP4 q11EdgeS000G007082F01LogP5 q11EdgeS000G007082F01LogP4_exact hBridge19
theorem q11EdgeS000G007082F01LogP6_exact : (q11EdgeS000G007082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G007082F01LogP6 := by
  have hBridge1 : q11EdgeS000G007082F01LogP6 = N3.frac (4388996613496310931314192850536548919583580387679103777242596127567421198796040029424163112498705505993359820490855601) (140494135870935965637741750933297503323744751065920128009861800602454795793939191988761292824445064996431073335707658360661730258592257201) := rfl
  have hBridge2 : q11EdgeS000G007082F01LogP5 = N3.frac (108468684090042403733550923462192523251119851644206849435448309166875927714825882969155446983218249) (1948566198138693325326715299526750758077796828679536422638392189533439571720026921353749895562276207565785590781001) := rfl
  have hBridge3 : q11EdgeS000G007082F01LogY = N3.frac (-6361073843) (268516833101) := rfl
  have hInt4 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6361073843 : Int) * (-6361073843 : Int) * (72101289658590289276201 : Int) = (40463260436098788649 : Int) * 268516833101 * 268516833101 := rfl
  have hBridge8 : (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) = N3.frac (40463260436098788649) (72101289658590289276201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F01LogY ^ 2) = (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) := pow_two q11EdgeS000G007082F01LogY
  have hBridge10 : (q11EdgeS000G007082F01LogY ^ 2) = N3.frac (40463260436098788649) (72101289658590289276201) := hBridge9.trans hBridge8
  have hInt11 : (1948566198138693325326715299526750758077796828679536422638392189533439571720026921353749895562276207565785590781001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (140494135870935965637741750933297503323744751065920128009861800602454795793939191988761292824445064996431073335707658360661730258592257201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108468684090042403733550923462192523251119851644206849435448309166875927714825882969155446983218249 : Int) * (40463260436098788649 : Int) * (140494135870935965637741750933297503323744751065920128009861800602454795793939191988761292824445064996431073335707658360661730258592257201 : Int) = (4388996613496310931314192850536548919583580387679103777242596127567421198796040029424163112498705505993359820490855601 : Int) * 1948566198138693325326715299526750758077796828679536422638392189533439571720026921353749895562276207565785590781001 * 72101289658590289276201 := rfl
  have hBridge15 : (q11EdgeS000G007082F01LogP5 * (q11EdgeS000G007082F01LogY ^ 2)) = N3.frac (4388996613496310931314192850536548919583580387679103777242596127567421198796040029424163112498705505993359820490855601) (140494135870935965637741750933297503323744751065920128009861800602454795793939191988761292824445064996431073335707658360661730258592257201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (140494135870935965637741750933297503323744751065920128009861800602454795793939191988761292824445064996431073335707658360661730258592257201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (140494135870935965637741750933297503323744751065920128009861800602454795793939191988761292824445064996431073335707658360661730258592257201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4388996613496310931314192850536548919583580387679103777242596127567421198796040029424163112498705505993359820490855601 : Int) * 140494135870935965637741750933297503323744751065920128009861800602454795793939191988761292824445064996431073335707658360661730258592257201 = (4388996613496310931314192850536548919583580387679103777242596127567421198796040029424163112498705505993359820490855601 : Int) * 140494135870935965637741750933297503323744751065920128009861800602454795793939191988761292824445064996431073335707658360661730258592257201 := rfl
  have hBridge19 : (q11EdgeS000G007082F01LogP5 * (q11EdgeS000G007082F01LogY ^ 2)) = q11EdgeS000G007082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F01LogY ^ 2) 5 q11EdgeS000G007082F01LogP5 q11EdgeS000G007082F01LogP6 q11EdgeS000G007082F01LogP5_exact hBridge19
def q11EdgeS000G007082F01LogPositive : QI := ⟨((2996389666367 : Rat) / 1099511627776), ((2996389666369 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082F01LogPositive_exact : logPos q11EdgeS000G007082F01LogArgument q11EdgeS000G007082F01LogK = q11EdgeS000G007082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G007082F01LogArgument q11EdgeS000G007082F01LogK q11EdgeS000G007082F01LogDown q11EdgeS000G007082F01LogUp q11EdgeS000G007082F01LogY q11EdgeS000G007082F01LogH0 q11EdgeS000G007082F01LogP6 q11EdgeS000G007082F01LogPositive
    q11EdgeS000G007082F01LogDown_exact q11EdgeS000G007082F01LogUp_exact q11EdgeS000G007082F01LogY_exact q11EdgeS000G007082F01LogH0_exact q11EdgeS000G007082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F01LogDown = N3.frac (131077879629) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G007082F01LogUp = N3.frac (1048623037033) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G007082F01LogY = N3.frac (-6361073843) (268516833101) := rfl
  have hBridge7 : q11EdgeS000G007082F01LogH0 = N3.frac (6753045335860412838917381769055101982996160939072782532465898760179932609048875174636630577707232162569110843738337228) (6751781876550572372257068512860191376739566011374593704442028936733368116009893282490743388123287059215447072056168465) := rfl
  have hBridge8 : q11EdgeS000G007082F01LogP6 = N3.frac (4388996613496310931314192850536548919583580387679103777242596127567421198796040029424163112498705505993359820490855601) (140494135870935965637741750933297503323744751065920128009861800602454795793939191988761292824445064996431073335707658360661730258592257201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (131077879629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131077879628 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G007082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (268516833101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268516833100 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-6361073843 : Int) * 1 < (0 : Int) * 268516833101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6361073842 rfl
  have hBridge16 : q11EdgeS000G007082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G007082F01LogY) = N3.frac (6361073843) (268516833101) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-6361073843) (268516833101))
  have hInt18 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6751781876550572372257068512860191376739566011374593704442028936733368116009893282490743388123287059215447072056168465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1812967087280086627267372908535202280054897460219444045327345606334646294544223320599387987926119936890867305448405308613944359965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-6361073843 : Int) * (6753045335860412838917381769055101982996160939072782532465898760179932609048875174636630577707232162569110843738337228 : Int) * (1812967087280086627267372908535202280054897460219444045327345606334646294544223320599387987926119936890867305448405308613944359965 : Int) = (-42956620046534822008818729609181476049734310118954193640496126892866699292923544981953127797507453421246694667871597277343927204 : Int) * 268516833101 * 6751781876550572372257068512860191376739566011374593704442028936733368116009893282490743388123287059215447072056168465 := rfl
  have hBridge22 : (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogH0) = N3.frac (-42956620046534822008818729609181476049734310118954193640496126892866699292923544981953127797507453421246694667871597277343927204) (1812967087280086627267372908535202280054897460219444045327345606334646294544223320599387987926119936890867305448405308613944359965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1812967087280086627267372908535202280054897460219444045327345606334646294544223320599387987926119936890867305448405308613944359965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1812967087280086627267372908535202280054897460219444045327345606334646294544223320599387987926119936890867305448405308613944359965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-42956620046534822008818729609181476049734310118954193640496126892866699292923544981953127797507453421246694667871597277343927204 : Int) * (1812967087280086627267372908535202280054897460219444045327345606334646294544223320599387987926119936890867305448405308613944359965 : Int) = (-85913240093069644017637459218362952099468620237908387280992253785733398585847089963906255595014906842493389335743194554687854408 : Int) * 1 * 1812967087280086627267372908535202280054897460219444045327345606334646294544223320599387987926119936890867305448405308613944359965 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogH0)) = N3.frac (-85913240093069644017637459218362952099468620237908387280992253785733398585847089963906255595014906842493389335743194554687854408) (1812967087280086627267372908535202280054897460219444045327345606334646294544223320599387987926119936890867305448405308613944359965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (140494135870935965637741750933297503323744751065920128009861800602454795793939191988761292824445064996431073335707658360661730258592257201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37725040433325329961807772761895756683561962092292466861820616394444695653098206802589012333070504410589779679534504643757333087764298698051782410301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6361073843 : Int) * (4388996613496310931314192850536548919583580387679103777242596127567421198796040029424163112498705505993359820490855601 : Int) * (37725040433325329961807772761895756683561962092292466861820616394444695653098206802589012333070504410589779679534504643757333087764298698051782410301 : Int) = (27918731555126964242177681756205649847853023656353346515100376892482214206625193323150994327080981965534440885811556984211144643 : Int) * 268516833101 * 140494135870935965637741750933297503323744751065920128009861800602454795793939191988761292824445064996431073335707658360661730258592257201 := rfl
  have hBridge32 : ((-q11EdgeS000G007082F01LogY) * q11EdgeS000G007082F01LogP6) = N3.frac (27918731555126964242177681756205649847853023656353346515100376892482214206625193323150994327080981965534440885811556984211144643) (37725040433325329961807772761895756683561962092292466861820616394444695653098206802589012333070504410589779679534504643757333087764298698051782410301) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (268516833101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-6361073843 : Int) * (-6361073843 : Int) * (72101289658590289276201 : Int) = (40463260436098788649 : Int) * 268516833101 * 268516833101 := rfl
  have hBridge37 : (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) = N3.frac (40463260436098788649) (72101289658590289276201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G007082F01LogY ^ 2) = (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogY) := pow_two q11EdgeS000G007082F01LogY
  have hBridge39 : (q11EdgeS000G007082F01LogY ^ 2) = N3.frac (40463260436098788649) (72101289658590289276201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 72101289658590289276201 - (40463260436098788649 : Int) * 1) * (72101289658590289276201 : Int) = (72060826398154190487552 : Int) * 1 * 72101289658590289276201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G007082F01LogY ^ 2)) = N3.frac (72060826398154190487552) (72101289658590289276201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (37725040433325329961807772761895756683561962092292466861820616394444695653098206802589012333070504410589779679534504643757333087764298698051782410301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (72101289658590289276201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (37703869131906949128143993704508714430325824800081118331637892474022626935169984245679895842545176583189219478209640632269634818466140104553767370752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (72060826398154190487552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (27918731555126964242177681756205649847853023656353346515100376892482214206625193323150994327080981965534440885811556984211144643 : Int) * 72101289658590289276201 * (37703869131906949128143993704508714430325824800081118331637892474022626935169984245679895842545176583189219478209640632269634818466140104553767370752 : Int) = (27918731555126964242177681756205649847853023656353346515100376892482214206625193323150994327080981965534440885811556984211144643 : Int) * 37725040433325329961807772761895756683561962092292466861820616394444695653098206802589012333070504410589779679534504643757333087764298698051782410301 * (72060826398154190487552 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G007082F01LogY) * q11EdgeS000G007082F01LogP6) / ((1 : Rat) - (q11EdgeS000G007082F01LogY ^ 2))) = N3.frac (27918731555126964242177681756205649847853023656353346515100376892482214206625193323150994327080981965534440885811556984211144643) (37703869131906949128143993704508714430325824800081118331637892474022626935169984245679895842545176583189219478209640632269634818466140104553767370752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37703869131906949128143993704508714430325824800081118331637892474022626935169984245679895842545176583189219478209640632269634818466140104553767370752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (18851934565953474564071996852254357215162912400040559165818946237011313467584992122839947921272588291594609739104820316134817409233070052276883685376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (27918731555126964242177681756205649847853023656353346515100376892482214206625193323150994327080981965534440885811556984211144643 : Int) * (18851934565953474564071996852254357215162912400040559165818946237011313467584992122839947921272588291594609739104820316134817409233070052276883685376 : Int) = (27918731555126964242177681756205649847853023656353346515100376892482214206625193323150994327080981965534440885811556984211144643 : Int) * 1 * 37703869131906949128143993704508714430325824800081118331637892474022626935169984245679895842545176583189219478209640632269634818466140104553767370752 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G007082F01LogY) * q11EdgeS000G007082F01LogP6) / ((1 : Rat) - (q11EdgeS000G007082F01LogY ^ 2)))) = N3.frac (27918731555126964242177681756205649847853023656353346515100376892482214206625193323150994327080981965534440885811556984211144643) (18851934565953474564071996852254357215162912400040559165818946237011313467584992122839947921272588291594609739104820316134817409233070052276883685376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G007082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G007082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G007082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G007082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1048623037033 : Int) * 137438953472 - (131077879629 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS000G007082F01LogUp - q11EdgeS000G007082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048623037032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (131077879629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (1048623037032 : Int) = (1 : Int) * 1099511627776 * (131077879629 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G007082F01LogUp - q11EdgeS000G007082F01LogDown) / q11EdgeS000G007082F01LogDown) = N3.frac (1) (1048623037032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1812967087280086627267372908535202280054897460219444045327345606334646294544223320599387987926119936890867305448405308613944359965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18851934565953474564071996852254357215162912400040559165818946237011313467584992122839947921272588291594609739104820316134817409233070052276883685376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21773984423676263121503156364353782583513163822046845836520882903748067055060665901880139849069839476791774248666067465135714107664195910379800656609280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-85913240093069644017637459218362952099468620237908387280992253785733398585847089963906255595014906842493389335743194554687854408 : Int) * 18851934565953474564071996852254357215162912400040559165818946237011313467584992122839947921272588291594609739104820316134817409233070052276883685376 - (27918731555126964242177681756205649847853023656353346515100376892482214206625193323150994327080981965534440885811556984211144643 : Int) * 1812967087280086627267372908535202280054897460219444045327345606334646294544223320599387987926119936890867305448405308613944359965) * (21773984423676263121503156364353782583513163822046845836520882903748067055060665901880139849069839476791774248666067465135714107664195910379800656609280 : Int) = (-1031829846608271997508205241796776321186157850999753666080660554607097941198078168666213370826492182926852154236506333451578211583552410680487590784201 : Int) * 1812967087280086627267372908535202280054897460219444045327345606334646294544223320599387987926119936890867305448405308613944359965 * 18851934565953474564071996852254357215162912400040559165818946237011313467584992122839947921272588291594609739104820316134817409233070052276883685376 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082F01LogY) * q11EdgeS000G007082F01LogP6) / ((1 : Rat) - (q11EdgeS000G007082F01LogY ^ 2))))) = N3.frac (-1031829846608271997508205241796776321186157850999753666080660554607097941198078168666213370826492182926852154236506333451578211583552410680487590784201) (21773984423676263121503156364353782583513163822046845836520882903748067055060665901880139849069839476791774248666067465135714107664195910379800656609280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G007082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21773984423676263121503156364353782583513163822046845836520882903748067055060665901880139849069839476791774248666067465135714107664195910379800656609280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2076528971068979560995402943072679766036335355953869422580803194403464036470476713359846100718482921294381546846968409074374590650958624876003328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1031829846608271997508205241796776321186157850999753666080660554607097941198078168666213370826492182926852154236506333451578211583552410680487590784201 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 21773984423676263121503156364353782583513163822046845836520882903748067055060665901880139849069839476791774248666067465135714107664195910379800656609280) * (2076528971068979560995402943072679766036335355953869422580803194403464036470476713359846100718482921294381546846968409074374590650958624876003328000000000000000000000 : Int) = (5658957844228858742365723594211606596519064373534957413554251585155866089129609143373653730703772766301660032110240274023211610562049856373004870058038339417367193479 : Int) * 21773984423676263121503156364353782583513163822046845836520882903748067055060665901880139849069839476791774248666067465135714107664195910379800656609280 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082F01LogY) * q11EdgeS000G007082F01LogP6) / ((1 : Rat) - (q11EdgeS000G007082F01LogY ^ 2))))) + ((q11EdgeS000G007082F01LogK : Rat) * L2.lo)) = N3.frac (5658957844228858742365723594211606596519064373534957413554251585155866089129609143373653730703772766301660032110240274023211610562049856373004870058038339417367193479) (2076528971068979560995402943072679766036335355953869422580803194403464036470476713359846100718482921294381546846968409074374590650958624876003328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1812967087280086627267372908535202280054897460219444045327345606334646294544223320599387987926119936890867305448405308613944359965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18851934565953474564071996852254357215162912400040559165818946237011313467584992122839947921272588291594609739104820316134817409233070052276883685376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21773984423676263121503156364353782583513163822046845836520882903748067055060665901880139849069839476791774248666067465135714107664195910379800656609280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-85913240093069644017637459218362952099468620237908387280992253785733398585847089963906255595014906842493389335743194554687854408 : Int) * 18851934565953474564071996852254357215162912400040559165818946237011313467584992122839947921272588291594609739104820316134817409233070052276883685376 + (27918731555126964242177681756205649847853023656353346515100376892482214206625193323150994327080981965534440885811556984211144643 : Int) * 1812967087280086627267372908535202280054897460219444045327345606334646294544223320599387987926119936890867305448405308613944359965) * (21773984423676263121503156364353782583513163822046845836520882903748067055060665901880139849069839476791774248666067465135714107664195910379800656609280 : Int) = (-1031829846608271997443712971904433033786727406142918614932120069960921710748196298044579456009187986350373357340949265111193653137327714046959846658871 : Int) * 1812967087280086627267372908535202280054897460219444045327345606334646294544223320599387987926119936890867305448405308613944359965 * 18851934565953474564071996852254357215162912400040559165818946237011313467584992122839947921272588291594609739104820316134817409233070052276883685376 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082F01LogY) * q11EdgeS000G007082F01LogP6) / ((1 : Rat) - (q11EdgeS000G007082F01LogY ^ 2))))) = N3.frac (-1031829846608271997443712971904433033786727406142918614932120069960921710748196298044579456009187986350373357340949265111193653137327714046959846658871) (21773984423676263121503156364353782583513163822046845836520882903748067055060665901880139849069839476791774248666067465135714107664195910379800656609280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21773984423676263121503156364353782583513163822046845836520882903748067055060665901880139849069839476791774248666067465135714107664195910379800656609280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048623037032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21773984423676263121503156364353782583513163822046845836520882903748067055060665901880139849069839476791774248666067465135714107664195910379800656609280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1031829846608271997443712971904433033786727406142918614932120069960921710748196298044579456009187986350373357340949265111193653137327714046959846658871 : Int) * 1048623037032 + (1 : Int) * 21773984423676263121503156364353782583513163822046845836520882903748067055060665901880139849069839476791774248666067465135714107664195910379800656609280) * (21773984423676263121503156364353782583513163822046845836520882903748067055060665901880139849069839476791774248666067465135714107664195910379800656609280 : Int) = (-1031829846587507639180800039488005544480073824656037501128717474872967334765005374666459396308668267615018882692629641116589537361728572405324308779831 : Int) * 21773984423676263121503156364353782583513163822046845836520882903748067055060665901880139849069839476791774248666067465135714107664195910379800656609280 * 1048623037032 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082F01LogY) * q11EdgeS000G007082F01LogP6) / ((1 : Rat) - (q11EdgeS000G007082F01LogY ^ 2))))) + ((q11EdgeS000G007082F01LogUp - q11EdgeS000G007082F01LogDown) / q11EdgeS000G007082F01LogDown)) = N3.frac (-1031829846587507639180800039488005544480073824656037501128717474872967334765005374666459396308668267615018882692629641116589537361728572405324308779831) (21773984423676263121503156364353782583513163822046845836520882903748067055060665901880139849069839476791774248666067465135714107664195910379800656609280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G007082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21773984423676263121503156364353782583513163822046845836520882903748067055060665901880139849069839476791774248666067465135714107664195910379800656609280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2076528971068979560995402943072679766036335355953869422580803194403464036470476713359846100718482921294381546846968409074374590650958624876003328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1031829846587507639180800039488005544480073824656037501128717474872967334765005374666459396308668267615018882692629641116589537361728572405324308779831 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 21773984423676263121503156364353782583513163822046845836520882903748067055060665901880139849069839476791774248666067465135714107664195910379800656609280) * (2076528971068979560995402943072679766036335355953869422580803194403464036470476713359846100718482921294381546846968409074374590650958624876003328000000000000000000000 : Int) = (5658957844230838985897379968189599210234436139797119745639479144724492301228604001697203596687551393594231465267222319219950404051171113023520058125953949124390738041 : Int) * 21773984423676263121503156364353782583513163822046845836520882903748067055060665901880139849069839476791774248666067465135714107664195910379800656609280 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082F01LogY) * q11EdgeS000G007082F01LogP6) / ((1 : Rat) - (q11EdgeS000G007082F01LogY ^ 2))))) + ((q11EdgeS000G007082F01LogUp - q11EdgeS000G007082F01LogDown) / q11EdgeS000G007082F01LogDown)) + ((q11EdgeS000G007082F01LogK : Rat) * L2.hi)) = N3.frac (5658957844230838985897379968189599210234436139797119745639479144724492301228604001697203596687551393594231465267222319219950404051171113023520058125953949124390738041) (2076528971068979560995402943072679766036335355953869422580803194403464036470476713359846100718482921294381546846968409074374590650958624876003328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2076528971068979560995402943072679766036335355953869422580803194403464036470476713359846100718482921294381546846968409074374590650958624876003328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996389666367 : Int) * 2076528971068979560995402943072679766036335355953869422580803194403464036470476713359846100718482921294381546846968409074374590650958624876003328000000000000000000000 ≤ (5658957844228858742365723594211606596519064373534957413554251585155866089129609143373653730703772766301660032110240274023211610562049856373004870058038339417367193479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1046861179147411165416042344569209536009734846298146302671156505120808879667028292359424813097218408101659897979631366573920491020873371587428790205386346396022472704 rfl
  have hInt115 : (5658957844228858742365723594211606596519064373534957413554251585155866089129609143373653730703772766301660032110240274023211610562049856373004870058038339417367193479 : Int) * 1099511627776 < ((2996389666367 : Int)+1) * 2076528971068979560995402943072679766036335355953869422580803194403464036470476713359846100718482921294381546846968409074374590650958624876003328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1029667791921568395579360598503470230026600509655723119909646689282655156803448421000421287621264513192721648867337042500454099630085253288574537794613653603977527295 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082F01LogY) * q11EdgeS000G007082F01LogP6) / ((1 : Rat) - (q11EdgeS000G007082F01LogY ^ 2))))) + ((q11EdgeS000G007082F01LogK : Rat) * L2.lo))) = N3.frac (2996389666367) 1099511627776 := root129_rdn_cert (2996389666367 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2076528971068979560995402943072679766036335355953869422580803194403464036470476713359846100718482921294381546846968409074374590650958624876003328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996389666369 : Int)-1) * 2076528971068979560995402943072679766036335355953869422580803194403464036470476713359846100718482921294381546846968409074374590650958624876003328000000000000000000000 < (5658957844230838985897379968189599210234436139797119745639479144724492301228604001697203596687551393594231465267222319219950404051171113023520058125953949124390738041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1147632996962826342449106508589723645875704398925103264766564155784207171977367201530668818072771749997785405004535953409569348020534728276089930574350287717915426815 rfl
  have hInt119 : (5658957844230838985897379968189599210234436139797119745639479144724492301228604001697203596687551393594231465267222319219950404051171113023520058125953949124390738041 : Int) * 1099511627776 ≤ (2996389666369 : Int) * 2076528971068979560995402943072679766036335355953869422580803194403464036470476713359846100718482921294381546846968409074374590650958624876003328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 928895974106153218546296434482956120160630957028766157814239038619256864493109511829177282645711171296596141842432455664805242630423896599913397425649712282084573184 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082F01LogY) * q11EdgeS000G007082F01LogP6) / ((1 : Rat) - (q11EdgeS000G007082F01LogY ^ 2))))) + ((q11EdgeS000G007082F01LogUp - q11EdgeS000G007082F01LogDown) / q11EdgeS000G007082F01LogDown)) + ((q11EdgeS000G007082F01LogK : Rat) * L2.hi))) = N3.frac (2996389666369) 1099511627776 := root129_rup_cert (2996389666369 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G007082F01LogPositive.lo = N3.frac (2996389666367) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G007082F01LogPositive.hi = N3.frac (2996389666369) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996389666367 : Int) * 1099511627776 = (2996389666367 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082F01LogY) * q11EdgeS000G007082F01LogP6) / ((1 : Rat) - (q11EdgeS000G007082F01LogY ^ 2))))) + ((q11EdgeS000G007082F01LogK : Rat) * L2.lo))) = q11EdgeS000G007082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996389666369 : Int) * 1099511627776 = (2996389666369 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G007082F01LogY * q11EdgeS000G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082F01LogY) * q11EdgeS000G007082F01LogP6) / ((1 : Rat) - (q11EdgeS000G007082F01LogY ^ 2))))) + ((q11EdgeS000G007082F01LogUp - q11EdgeS000G007082F01LogDown) / q11EdgeS000G007082F01LogDown)) + ((q11EdgeS000G007082F01LogK : Rat) * L2.hi))) = q11EdgeS000G007082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G007082F01LogValue : QI := ⟨((2996389666367 : Rat) / 1099511627776), ((2996389666369 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082F01LogValue_exact : logI q11EdgeS000G007082F01LogArgument = q11EdgeS000G007082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G007082F01LogArgument q11EdgeS000G007082F01LogK q11EdgeS000G007082F01LogPositive q11EdgeS000G007082F01LogValue q11EdgeS000G007082F01LogK_exact q11EdgeS000G007082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F01LogArgument = N3.frac (381512086631379576693234927901820334900205561) (25001654585010863733774739594080414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001654585010863733774739594080414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001654585010863733774739594080414024999999 rfl
  have hInt7 : (0 : Int) * 25001654585010863733774739594080414025000000 < (381512086631379576693234927901820334900205561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381512086631379576693234927901820334900205560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G007082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082F01LogPositive.lo = N3.frac (2996389666367) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G007082F01LogPositive.hi = N3.frac (2996389666369) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G007082F01LogValue.lo = N3.frac (2996389666367) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G007082F01LogValue.hi = N3.frac (2996389666369) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2996389666367 : Int) * 1099511627776 = (2996389666367 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G007082F01LogPositive.lo = q11EdgeS000G007082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2996389666369 : Int) * 1099511627776 = (2996389666369 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G007082F01LogPositive.hi = q11EdgeS000G007082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G007082F01AtanMagnitude : Rat := ((19532223332189606591669 : Rat) / 65866021950000000000)
def q11EdgeS000G007082F01AtanReduced : Rat := ((65866021950000000000 : Rat) / 19532223332189606591669)
def q11EdgeS000G007082F01AtanRatio : Rat := ((65866021950000000000 : Rat) / 19532223332189606591669)
def q11EdgeS000G007082F01AtanDown : Rat := ((115866957 : Rat) / 34359738368)
def q11EdgeS000G007082F01AtanUp : Rat := ((3707742625 : Rat) / 1099511627776)
def q11EdgeS000G007082F01AtanIndex : Nat := 0
theorem q11EdgeS000G007082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G007082F01AtanArgument = q11EdgeS000G007082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G007082F01AtanArgument = N3.frac (19532223332189606591669) (65866021950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt5 : (0 : Int) * 65866021950000000000 ≤ (19532223332189606591669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19532223332189606591669 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G007082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G007082F01AtanMagnitude = N3.frac (19532223332189606591669) (65866021950000000000) := rfl
  have hInt8 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19532223332189606591669 : Int) * 65866021950000000000 = (19532223332189606591669 : Int) * 65866021950000000000 := rfl
  have hBridge11 : q11EdgeS000G007082F01AtanArgument = q11EdgeS000G007082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G007082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G007082F01AtanMagnitude = q11EdgeS000G007082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G007082F01AtanMagnitude = N3.frac (19532223332189606591669) (65866021950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt5 : (1 : Int) * 65866021950000000000 < (19532223332189606591669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19466357310239606591668 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G007082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19532223332189606591669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19532223332189606591669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 65866021950000000000 * (19532223332189606591669 : Int) = (65866021950000000000 : Int) * 1 * (19532223332189606591669 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G007082F01AtanMagnitude) = N3.frac (65866021950000000000) (19532223332189606591669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G007082F01AtanReduced = N3.frac (65866021950000000000) (19532223332189606591669) := rfl
  have hInt14 : (19532223332189606591669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19532223332189606591669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (65866021950000000000 : Int) * 19532223332189606591669 = (65866021950000000000 : Int) * 19532223332189606591669 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G007082F01AtanMagnitude) = q11EdgeS000G007082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G007082F01AtanIndex_exact : atIdx q11EdgeS000G007082F01AtanReduced = q11EdgeS000G007082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G007082F01AtanReduced = N3.frac (65866021950000000000) (19532223332189606591669) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19532223332189606591669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19532223332189606591668 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (65866021950000000000 : Int) * 8 < (1 : Int) * 19532223332189606591669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19005295156589606591668 rfl
  have hBridge13 : q11EdgeS000G007082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G007082F01AtanIndex]
theorem q11EdgeS000G007082F01AtanRatio_exact : (q11EdgeS000G007082F01AtanReduced - (q11EdgeS000G007082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G007082F01AtanReduced * ((q11EdgeS000G007082F01AtanIndex : Rat) / 4)) = q11EdgeS000G007082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G007082F01AtanReduced = N3.frac (65866021950000000000) (19532223332189606591669) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G007082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G007082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G007082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G007082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19532223332189606591669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19532223332189606591669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((65866021950000000000 : Int) * 1 - (0 : Int) * 19532223332189606591669) * (19532223332189606591669 : Int) = (65866021950000000000 : Int) * 19532223332189606591669 * 1 := rfl
  have hBridge16 : (q11EdgeS000G007082F01AtanReduced - ((q11EdgeS000G007082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (65866021950000000000) (19532223332189606591669) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19532223332189606591669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65866021950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19532223332189606591669 * 1 := rfl
  have hBridge22 : (q11EdgeS000G007082F01AtanReduced * ((q11EdgeS000G007082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G007082F01AtanReduced * ((q11EdgeS000G007082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19532223332189606591669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19532223332189606591669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (65866021950000000000 : Int) * 1 * (19532223332189606591669 : Int) = (65866021950000000000 : Int) * 19532223332189606591669 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082F01AtanReduced - ((q11EdgeS000G007082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082F01AtanReduced * ((q11EdgeS000G007082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (65866021950000000000) (19532223332189606591669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G007082F01AtanRatio = N3.frac (65866021950000000000) (19532223332189606591669) := rfl
  have hInt35 : (19532223332189606591669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19532223332189606591669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (65866021950000000000 : Int) * 19532223332189606591669 = (65866021950000000000 : Int) * 19532223332189606591669 := rfl
  have hBridge38 : ((q11EdgeS000G007082F01AtanReduced - ((q11EdgeS000G007082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082F01AtanReduced * ((q11EdgeS000G007082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G007082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G007082F01AtanDown_exact : rdn q11EdgeS000G007082F01AtanRatio = q11EdgeS000G007082F01AtanDown := by
  have hBridge1 : q11EdgeS000G007082F01AtanRatio = N3.frac (65866021950000000000) (19532223332189606591669) := rfl
  have hInt2 : 0 < (19532223332189606591669 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (3707742624 : Int) * 19532223332189606591669 ≤ (65866021950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19127530073477485400544 rfl
  have hInt4 : (65866021950000000000 : Int) * 1099511627776 < ((3707742624 : Int)+1) * 19532223332189606591669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404693258712121191124 rfl
  have hBridge5 : (rdn q11EdgeS000G007082F01AtanRatio) = N3.frac (3707742624) 1099511627776 := root129_rdn_cert (3707742624 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082F01AtanDown = N3.frac (115866957) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3707742624 : Int) * 34359738368 = (115866957 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G007082F01AtanRatio) = q11EdgeS000G007082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G007082F01AtanUp_exact : rup q11EdgeS000G007082F01AtanRatio = q11EdgeS000G007082F01AtanUp := by
  have hBridge1 : q11EdgeS000G007082F01AtanRatio = N3.frac (65866021950000000000) (19532223332189606591669) := rfl
  have hInt2 : 0 < (19532223332189606591669 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((3707742625 : Int)-1) * 19532223332189606591669 < (65866021950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19127530073477485400543 rfl
  have hInt4 : (65866021950000000000 : Int) * 1099511627776 ≤ (3707742625 : Int) * 19532223332189606591669 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 404693258712121191125 rfl
  have hBridge5 : (rup q11EdgeS000G007082F01AtanRatio) = N3.frac (3707742625) 1099511627776 := root129_rup_cert (3707742625 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082F01AtanUp = N3.frac (3707742625) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3707742625 : Int) * 1099511627776 = (3707742625 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G007082F01AtanRatio) = q11EdgeS000G007082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G007082F01AtanH0 : Rat := ((882993620165519788637908397016465373729367614078092506176012182932072955101451830804450884355302833569289733 : Rat) / (385 * 2 ^ 350))
def q11EdgeS000G007082F01AtanH1 : Rat := ((747922420493087296166453407909650046998947676373906784910411575741869673284775599669129 : Rat) / (1155 * 2 ^ 280))
def q11EdgeS000G007082F01AtanH2 : Rat := ((126702821766658175983543392356909143815107887440090266614208901173 : Rat) / (385 * 2 ^ 210))
def q11EdgeS000G007082F01AtanH3 : Rat := ((15331626722933032914189851563031781832449015 : Rat) / (77 * 2 ^ 140))
def q11EdgeS000G007082F01AtanH4 : Rat := ((12986387001526004379023 : Rat) / (99 * 2 ^ 70))
def q11EdgeS000G007082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082F01AtanP1 : Rat := ((13425151724439849 : Rat) / (1 * 2 ^ 70))
def q11EdgeS000G007082F01AtanP2 : Rat := ((180234698824230251297492819142801 : Rat) / (1 * 2 ^ 140))
def q11EdgeS000G007082F01AtanP3 : Rat := ((2419678177724011583222627809595545966346065877049 : Rat) / (1 * 2 ^ 210))
def q11EdgeS000G007082F01AtanP4 : Rat := ((32484546660260985529490959984670877292234923587633305112430125601 : Rat) / (1 * 2 ^ 280))
def q11EdgeS000G007082F01AtanP5 : Rat := ((436109967613649507535153748504780311110737636921635770115056236162198964439474249 : Rat) / (1 * 2 ^ 350))
def q11EdgeS000G007082F01AtanP6 : Rat := ((5854842483753793385162216459583843657075654856291931350922559479119233941495329459925693584948401 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS000G007082F01AtanH6_exact : hsum (-q11EdgeS000G007082F01AtanDown ^ 2) 6 0 = q11EdgeS000G007082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G007082F01AtanDown = N3.frac (115866957) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115866957 : Int) * (115866957 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13425151724439849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F01AtanDown ^ 2) = (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) := pow_two q11EdgeS000G007082F01AtanDown
  have hBridge8 : (q11EdgeS000G007082F01AtanDown ^ 2) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F01AtanDown ^ 2)) = N3.frac (-13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G007082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G007082F01AtanH5_exact : hsum (-q11EdgeS000G007082F01AtanDown ^ 2) 5 1 = q11EdgeS000G007082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G007082F01AtanDown = N3.frac (115866957) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115866957 : Int) * (115866957 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13425151724439849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F01AtanDown ^ 2) = (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) := pow_two q11EdgeS000G007082F01AtanDown
  have hBridge8 : (q11EdgeS000G007082F01AtanDown ^ 2) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F01AtanDown ^ 2)) = N3.frac (-13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13425151724439849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F01AtanDown ^ 2)) * q11EdgeS000G007082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082F01AtanDown ^ 2)) * q11EdgeS000G007082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082F01AtanDown ^ 2)) * q11EdgeS000G007082F01AtanH6)) = q11EdgeS000G007082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F01AtanDown ^ 2) 5 0 q11EdgeS000G007082F01AtanH6 q11EdgeS000G007082F01AtanH5 q11EdgeS000G007082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_593a77ea59498a7b : q11EdgeS000G007082F01AtanH4 = N3.frac (12986387001526004379023) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS000G007082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F01AtanH4_exact : hsum (-q11EdgeS000G007082F01AtanDown ^ 2) 4 2 = q11EdgeS000G007082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G007082F01AtanDown = N3.frac (115866957) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115866957 : Int) * (115866957 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13425151724439849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F01AtanDown ^ 2) = (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) := pow_two q11EdgeS000G007082F01AtanDown
  have hBridge8 : (q11EdgeS000G007082F01AtanDown ^ 2) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F01AtanDown ^ 2)) = N3.frac (-13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F01AtanH4 = N3.frac (12986387001526004379023) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_593a77ea59498a7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13425151724439849 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-13425151724439849 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F01AtanDown ^ 2)) * q11EdgeS000G007082F01AtanH5) = N3.frac (-13425151724439849) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-13425151724439849 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12986387001526004379023 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082F01AtanDown ^ 2)) * q11EdgeS000G007082F01AtanH5)) = N3.frac (12986387001526004379023) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12986387001526004379023 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12986387001526004379023 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082F01AtanDown ^ 2)) * q11EdgeS000G007082F01AtanH5)) = q11EdgeS000G007082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F01AtanDown ^ 2) 4 1 q11EdgeS000G007082F01AtanH5 q11EdgeS000G007082F01AtanH4 q11EdgeS000G007082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cf07c527e30c497a : q11EdgeS000G007082F01AtanH3 = N3.frac (15331626722933032914189851563031781832449015) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS000G007082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F01AtanH3_exact : hsum (-q11EdgeS000G007082F01AtanDown ^ 2) 3 3 = q11EdgeS000G007082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G007082F01AtanDown = N3.frac (115866957) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115866957 : Int) * (115866957 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13425151724439849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F01AtanDown ^ 2) = (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) := pow_two q11EdgeS000G007082F01AtanDown
  have hBridge8 : (q11EdgeS000G007082F01AtanDown ^ 2) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F01AtanDown ^ 2)) = N3.frac (-13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F01AtanH3 = N3.frac (15331626722933032914189851563031781832449015) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_cf07c527e30c497a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F01AtanH4 = N3.frac (12986387001526004379023) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_593a77ea59498a7b
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13425151724439849 : Int) * (12986387001526004379023 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-19371579538642230850678487709528987503 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F01AtanDown ^ 2)) * q11EdgeS000G007082F01AtanH4) = N3.frac (-19371579538642230850678487709528987503) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-19371579538642230850678487709528987503 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15331626722933032914189851563031781832449015 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082F01AtanDown ^ 2)) * q11EdgeS000G007082F01AtanH4)) = N3.frac (15331626722933032914189851563031781832449015) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15331626722933032914189851563031781832449015 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15331626722933032914189851563031781832449015 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082F01AtanDown ^ 2)) * q11EdgeS000G007082F01AtanH4)) = q11EdgeS000G007082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F01AtanDown ^ 2) 3 2 q11EdgeS000G007082F01AtanH4 q11EdgeS000G007082F01AtanH3 q11EdgeS000G007082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_334b93e7e704764e : q11EdgeS000G007082F01AtanH2 = N3.frac (126702821766658175983543392356909143815107887440090266614208901173) (((385 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS000G007082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F01AtanH2_exact : hsum (-q11EdgeS000G007082F01AtanDown ^ 2) 2 4 = q11EdgeS000G007082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G007082F01AtanDown = N3.frac (115866957) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115866957 : Int) * (115866957 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13425151724439849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F01AtanDown ^ 2) = (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) := pow_two q11EdgeS000G007082F01AtanDown
  have hBridge8 : (q11EdgeS000G007082F01AtanDown ^ 2) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F01AtanDown ^ 2)) = N3.frac (-13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F01AtanH2 = N3.frac (126702821766658175983543392356909143815107887440090266614208901173) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_334b93e7e704764e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F01AtanH3 = N3.frac (15331626722933032914189851563031781832449015) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_cf07c527e30c497a
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13425151724439849 : Int) * (15331626722933032914189851563031781832449015 : Int) * (((77 * 2 ^ 210 : Nat) : Int) : Int) = (-205829414937852477846940001369013712554842739076572726798735 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F01AtanDown ^ 2)) * q11EdgeS000G007082F01AtanH3) = N3.frac (-205829414937852477846940001369013712554842739076572726798735) (((77 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 210 : Nat) : Int) + (-205829414937852477846940001369013712554842739076572726798735 : Int) * 5) * (((385 * 2 ^ 210 : Nat) : Int) : Int) = (126702821766658175983543392356909143815107887440090266614208901173 : Int) * 5 * ((77 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082F01AtanDown ^ 2)) * q11EdgeS000G007082F01AtanH3)) = N3.frac (126702821766658175983543392356909143815107887440090266614208901173) (((385 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (126702821766658175983543392356909143815107887440090266614208901173 : Int) * ((385 * 2 ^ 210 : Nat) : Int) = (126702821766658175983543392356909143815107887440090266614208901173 : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082F01AtanDown ^ 2)) * q11EdgeS000G007082F01AtanH3)) = q11EdgeS000G007082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F01AtanDown ^ 2) 2 3 q11EdgeS000G007082F01AtanH3 q11EdgeS000G007082F01AtanH2 q11EdgeS000G007082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cbcd6218771e53b9 : q11EdgeS000G007082F01AtanH1 = N3.frac (747922420493087296166453407909650046998947676373906784910411575741869673284775599669129) (((1155 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS000G007082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F01AtanH1_exact : hsum (-q11EdgeS000G007082F01AtanDown ^ 2) 1 5 = q11EdgeS000G007082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G007082F01AtanDown = N3.frac (115866957) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115866957 : Int) * (115866957 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13425151724439849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F01AtanDown ^ 2) = (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) := pow_two q11EdgeS000G007082F01AtanDown
  have hBridge8 : (q11EdgeS000G007082F01AtanDown ^ 2) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F01AtanDown ^ 2)) = N3.frac (-13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F01AtanH1 = N3.frac (747922420493087296166453407909650046998947676373906784910411575741869673284775599669129) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_cbcd6218771e53b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F01AtanH2 = N3.frac (126702821766658175983543392356909143815107887440090266614208901173) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_334b93e7e704764e
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13425151724439849 : Int) * (126702821766658175983543392356909143815107887440090266614208901173 : Int) * (((385 * 2 ^ 280 : Nat) : Int) : Int) = (-1701004606132045846475405801577352792985553722310257178734002536158839743224042877 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F01AtanDown ^ 2)) * q11EdgeS000G007082F01AtanH2) = N3.frac (-1701004606132045846475405801577352792985553722310257178734002536158839743224042877) (((385 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 280 : Nat) : Int) + (-1701004606132045846475405801577352792985553722310257178734002536158839743224042877 : Int) * 3) * (((1155 * 2 ^ 280 : Nat) : Int) : Int) = (747922420493087296166453407909650046998947676373906784910411575741869673284775599669129 : Int) * 3 * ((385 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082F01AtanDown ^ 2)) * q11EdgeS000G007082F01AtanH2)) = N3.frac (747922420493087296166453407909650046998947676373906784910411575741869673284775599669129) (((1155 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (747922420493087296166453407909650046998947676373906784910411575741869673284775599669129 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) = (747922420493087296166453407909650046998947676373906784910411575741869673284775599669129 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082F01AtanDown ^ 2)) * q11EdgeS000G007082F01AtanH2)) = q11EdgeS000G007082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F01AtanDown ^ 2) 1 4 q11EdgeS000G007082F01AtanH2 q11EdgeS000G007082F01AtanH1 q11EdgeS000G007082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4b946d147a887626 : q11EdgeS000G007082F01AtanH0 = N3.frac (882993620165519788637908397016465373729367614078092506176012182932072955101451830804450884355302833569289733) (((385 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS000G007082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F01AtanH0_exact : hsum (-q11EdgeS000G007082F01AtanDown ^ 2) 0 6 = q11EdgeS000G007082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G007082F01AtanDown = N3.frac (115866957) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115866957 : Int) * (115866957 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13425151724439849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F01AtanDown ^ 2) = (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) := pow_two q11EdgeS000G007082F01AtanDown
  have hBridge8 : (q11EdgeS000G007082F01AtanDown ^ 2) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F01AtanDown ^ 2)) = N3.frac (-13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F01AtanH0 = N3.frac (882993620165519788637908397016465373729367614078092506176012182932072955101451830804450884355302833569289733) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_4b946d147a887626
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F01AtanH1 = N3.frac (747922420493087296166453407909650046998947676373906784910411575741869673284775599669129) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_cbcd6218771e53b9
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13425151724439849 : Int) * (747922420493087296166453407909650046998947676373906784910411575741869673284775599669129 : Int) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (-3346990657743332257647674838098477309906751695726462959520231892352192614820302506258592095555754240507 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F01AtanDown ^ 2)) * q11EdgeS000G007082F01AtanH1) = N3.frac (-3346990657743332257647674838098477309906751695726462959520231892352192614820302506258592095555754240507) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 350 : Nat) : Int) + (-3346990657743332257647674838098477309906751695726462959520231892352192614820302506258592095555754240507 : Int) * 1) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (882993620165519788637908397016465373729367614078092506176012182932072955101451830804450884355302833569289733 : Int) * 1 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082F01AtanDown ^ 2)) * q11EdgeS000G007082F01AtanH1)) = N3.frac (882993620165519788637908397016465373729367614078092506176012182932072955101451830804450884355302833569289733) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (882993620165519788637908397016465373729367614078092506176012182932072955101451830804450884355302833569289733 : Int) * ((385 * 2 ^ 350 : Nat) : Int) = (882993620165519788637908397016465373729367614078092506176012182932072955101451830804450884355302833569289733 : Int) * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082F01AtanDown ^ 2)) * q11EdgeS000G007082F01AtanH1)) = q11EdgeS000G007082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F01AtanDown ^ 2) 0 5 q11EdgeS000G007082F01AtanH1 q11EdgeS000G007082F01AtanH0 q11EdgeS000G007082F01AtanH1_exact hBridge33
theorem q11EdgeS000G007082F01AtanP0_exact : (q11EdgeS000G007082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G007082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G007082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_346138f39ec1be13 : q11EdgeS000G007082F01AtanP1 = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS000G007082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F01AtanP1_exact : (q11EdgeS000G007082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G007082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G007082F01AtanP1 = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_346138f39ec1be13
  have hBridge2 : q11EdgeS000G007082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082F01AtanDown = N3.frac (115866957) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115866957 : Int) * (115866957 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13425151724439849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F01AtanDown ^ 2) = (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) := pow_two q11EdgeS000G007082F01AtanDown
  have hBridge10 : (q11EdgeS000G007082F01AtanDown ^ 2) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13425151724439849 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13425151724439849 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F01AtanP0 * (q11EdgeS000G007082F01AtanDown ^ 2)) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13425151724439849 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (13425151724439849 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F01AtanP0 * (q11EdgeS000G007082F01AtanDown ^ 2)) = q11EdgeS000G007082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F01AtanDown ^ 2) 0 q11EdgeS000G007082F01AtanP0 q11EdgeS000G007082F01AtanP1 q11EdgeS000G007082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_82a061d654dddf50 : q11EdgeS000G007082F01AtanP2 = N3.frac (180234698824230251297492819142801) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS000G007082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F01AtanP2_exact : (q11EdgeS000G007082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G007082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G007082F01AtanP2 = N3.frac (180234698824230251297492819142801) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_82a061d654dddf50
  have hBridge2 : q11EdgeS000G007082F01AtanP1 = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_346138f39ec1be13
  have hBridge3 : q11EdgeS000G007082F01AtanDown = N3.frac (115866957) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115866957 : Int) * (115866957 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13425151724439849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F01AtanDown ^ 2) = (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) := pow_two q11EdgeS000G007082F01AtanDown
  have hBridge10 : (q11EdgeS000G007082F01AtanDown ^ 2) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13425151724439849 : Int) * (13425151724439849 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (180234698824230251297492819142801 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F01AtanP1 * (q11EdgeS000G007082F01AtanDown ^ 2)) = N3.frac (180234698824230251297492819142801) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (180234698824230251297492819142801 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (180234698824230251297492819142801 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F01AtanP1 * (q11EdgeS000G007082F01AtanDown ^ 2)) = q11EdgeS000G007082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F01AtanDown ^ 2) 1 q11EdgeS000G007082F01AtanP1 q11EdgeS000G007082F01AtanP2 q11EdgeS000G007082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_aafd38f46a1f2942 : q11EdgeS000G007082F01AtanP3 = N3.frac (2419678177724011583222627809595545966346065877049) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS000G007082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F01AtanP3_exact : (q11EdgeS000G007082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G007082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G007082F01AtanP3 = N3.frac (2419678177724011583222627809595545966346065877049) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_aafd38f46a1f2942
  have hBridge2 : q11EdgeS000G007082F01AtanP2 = N3.frac (180234698824230251297492819142801) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_82a061d654dddf50
  have hBridge3 : q11EdgeS000G007082F01AtanDown = N3.frac (115866957) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115866957 : Int) * (115866957 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13425151724439849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F01AtanDown ^ 2) = (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) := pow_two q11EdgeS000G007082F01AtanDown
  have hBridge10 : (q11EdgeS000G007082F01AtanDown ^ 2) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (180234698824230251297492819142801 : Int) * (13425151724439849 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (2419678177724011583222627809595545966346065877049 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F01AtanP2 * (q11EdgeS000G007082F01AtanDown ^ 2)) = N3.frac (2419678177724011583222627809595545966346065877049) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2419678177724011583222627809595545966346065877049 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (2419678177724011583222627809595545966346065877049 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F01AtanP2 * (q11EdgeS000G007082F01AtanDown ^ 2)) = q11EdgeS000G007082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F01AtanDown ^ 2) 2 q11EdgeS000G007082F01AtanP2 q11EdgeS000G007082F01AtanP3 q11EdgeS000G007082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_37e6e3b97cbb96de : q11EdgeS000G007082F01AtanP4 = N3.frac (32484546660260985529490959984670877292234923587633305112430125601) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS000G007082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F01AtanP4_exact : (q11EdgeS000G007082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G007082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G007082F01AtanP4 = N3.frac (32484546660260985529490959984670877292234923587633305112430125601) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_37e6e3b97cbb96de
  have hBridge2 : q11EdgeS000G007082F01AtanP3 = N3.frac (2419678177724011583222627809595545966346065877049) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_aafd38f46a1f2942
  have hBridge3 : q11EdgeS000G007082F01AtanDown = N3.frac (115866957) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115866957 : Int) * (115866957 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13425151724439849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F01AtanDown ^ 2) = (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) := pow_two q11EdgeS000G007082F01AtanDown
  have hBridge10 : (q11EdgeS000G007082F01AtanDown ^ 2) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2419678177724011583222627809595545966346065877049 : Int) * (13425151724439849 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (32484546660260985529490959984670877292234923587633305112430125601 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F01AtanP3 * (q11EdgeS000G007082F01AtanDown ^ 2)) = N3.frac (32484546660260985529490959984670877292234923587633305112430125601) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32484546660260985529490959984670877292234923587633305112430125601 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (32484546660260985529490959984670877292234923587633305112430125601 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F01AtanP3 * (q11EdgeS000G007082F01AtanDown ^ 2)) = q11EdgeS000G007082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F01AtanDown ^ 2) 3 q11EdgeS000G007082F01AtanP3 q11EdgeS000G007082F01AtanP4 q11EdgeS000G007082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ea5349b2c3c94a85 : q11EdgeS000G007082F01AtanP5 = N3.frac (436109967613649507535153748504780311110737636921635770115056236162198964439474249) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS000G007082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F01AtanP5_exact : (q11EdgeS000G007082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G007082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G007082F01AtanP5 = N3.frac (436109967613649507535153748504780311110737636921635770115056236162198964439474249) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_ea5349b2c3c94a85
  have hBridge2 : q11EdgeS000G007082F01AtanP4 = N3.frac (32484546660260985529490959984670877292234923587633305112430125601) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_37e6e3b97cbb96de
  have hBridge3 : q11EdgeS000G007082F01AtanDown = N3.frac (115866957) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115866957 : Int) * (115866957 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13425151724439849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F01AtanDown ^ 2) = (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) := pow_two q11EdgeS000G007082F01AtanDown
  have hBridge10 : (q11EdgeS000G007082F01AtanDown ^ 2) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32484546660260985529490959984670877292234923587633305112430125601 : Int) * (13425151724439849 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (436109967613649507535153748504780311110737636921635770115056236162198964439474249 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F01AtanP4 * (q11EdgeS000G007082F01AtanDown ^ 2)) = N3.frac (436109967613649507535153748504780311110737636921635770115056236162198964439474249) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (436109967613649507535153748504780311110737636921635770115056236162198964439474249 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (436109967613649507535153748504780311110737636921635770115056236162198964439474249 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F01AtanP4 * (q11EdgeS000G007082F01AtanDown ^ 2)) = q11EdgeS000G007082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F01AtanDown ^ 2) 4 q11EdgeS000G007082F01AtanP4 q11EdgeS000G007082F01AtanP5 q11EdgeS000G007082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a46e58a7803eabcb : q11EdgeS000G007082F01AtanP6 = N3.frac (5854842483753793385162216459583843657075654856291931350922559479119233941495329459925693584948401) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS000G007082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F01AtanP6_exact : (q11EdgeS000G007082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G007082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G007082F01AtanP6 = N3.frac (5854842483753793385162216459583843657075654856291931350922559479119233941495329459925693584948401) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_a46e58a7803eabcb
  have hBridge2 : q11EdgeS000G007082F01AtanP5 = N3.frac (436109967613649507535153748504780311110737636921635770115056236162198964439474249) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_ea5349b2c3c94a85
  have hBridge3 : q11EdgeS000G007082F01AtanDown = N3.frac (115866957) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115866957 : Int) * (115866957 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13425151724439849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F01AtanDown ^ 2) = (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanDown) := pow_two q11EdgeS000G007082F01AtanDown
  have hBridge10 : (q11EdgeS000G007082F01AtanDown ^ 2) = N3.frac (13425151724439849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (436109967613649507535153748504780311110737636921635770115056236162198964439474249 : Int) * (13425151724439849 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (5854842483753793385162216459583843657075654856291931350922559479119233941495329459925693584948401 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F01AtanP5 * (q11EdgeS000G007082F01AtanDown ^ 2)) = N3.frac (5854842483753793385162216459583843657075654856291931350922559479119233941495329459925693584948401) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5854842483753793385162216459583843657075654856291931350922559479119233941495329459925693584948401 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (5854842483753793385162216459583843657075654856291931350922559479119233941495329459925693584948401 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F01AtanP5 * (q11EdgeS000G007082F01AtanDown ^ 2)) = q11EdgeS000G007082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F01AtanDown ^ 2) 5 q11EdgeS000G007082F01AtanP5 q11EdgeS000G007082F01AtanP6 q11EdgeS000G007082F01AtanP5_exact hBridge19
def q11EdgeS000G007082F01AtanSeries : QI := ⟨((1570218955423462143380067922230478591334513099171576800370862434164807510396101477185376470738097724978666426840518041519420789830196917827 : Rat) / (5005 * 2 ^ 455)), ((1570218955846961039225852784663555969015003831089339992193960970444524927488872033442755879331859669776034205413039089133719596108167514557 : Rat) / (5005 * 2 ^ 455))⟩
def q11EdgeS000G007082F01AtanShifted : QI := ⟨((1570218955423462143380067922230478591334513099171576800370862434164807510396101477185376470738097724978666426840518041519420789830196917827 : Rat) / (5005 * 2 ^ 455)), ((1570218955846961039225852784663555969015003831089339992193960970444524927488872033442755879331859669776034205413039089133719596108167514557 : Rat) / (5005 * 2 ^ 455))⟩
def q11EdgeS000G007082F01AtanPositive : QI := ⟨((13920945395210117645821273567104177560542801109335214367075052238782301875991502726947491389522099974561449462656892870891596323541232307769318238292386039 : Rat) / (95462799072265625 * 2 ^ 455)), ((13920945395218195246265571255857243916619768057908224226470359446706826843715090525300167841706368891126311198043147152904889271605791527470831491236126473 : Rat) / (95462799072265625 * 2 ^ 455))⟩
def q11EdgeS000G007082F01AtanValue : QI := ⟨((1723401097607 : Rat) / 1099511627776), ((1723401097609 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_598b7afd22decace : q11EdgeS000G007082F01AtanSeries.lo = N3.frac (1570218955423462143380067922230478591334513099171576800370862434164807510396101477185376470738097724978666426840518041519420789830196917827) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G007082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1afa771de8cb6e09 : q11EdgeS000G007082F01AtanSeries.hi = N3.frac (1570218955846961039225852784663555969015003831089339992193960970444524927488872033442755879331859669776034205413039089133719596108167514557) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G007082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F01AtanSeries_exact : atser q11EdgeS000G007082F01AtanRatio = q11EdgeS000G007082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G007082F01AtanRatio q11EdgeS000G007082F01AtanDown q11EdgeS000G007082F01AtanUp q11EdgeS000G007082F01AtanH0 q11EdgeS000G007082F01AtanP6 q11EdgeS000G007082F01AtanSeries
    q11EdgeS000G007082F01AtanDown_exact q11EdgeS000G007082F01AtanUp_exact q11EdgeS000G007082F01AtanH0_exact q11EdgeS000G007082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F01AtanDown = N3.frac (115866957) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G007082F01AtanUp = N3.frac (3707742625) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G007082F01AtanH0 = N3.frac (882993620165519788637908397016465373729367614078092506176012182932072955101451830804450884355302833569289733) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_4b946d147a887626
  have hBridge7 : q11EdgeS000G007082F01AtanP6 = N3.frac (5854842483753793385162216459583843657075654856291931350922559479119233941495329459925693584948401) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_a46e58a7803eabcb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (115866957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115866957 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G007082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (115866957 : Int) * (882993620165519788637908397016465373729367614078092506176012182932072955101451830804450884355302833569289733 : Int) * (((385 * 2 ^ 385 : Nat) : Int) : Int) = (102309783818992614232757620807045721749889566977578939055118238031266631009602849917390586026207846139151050014052481 : Int) * 34359738368 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanH0) = N3.frac (102309783818992614232757620807045721749889566977578939055118238031266631009602849917390586026207846139151050014052481) (((385 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (115866957 : Int) * (5854842483753793385162216459583843657075654856291931350922559479119233941495329459925693584948401 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (678382782306873976745474972547293450909107646980818389284296109497050676972179854234043561802392225885757 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanP6) = N3.frac (678382782306873976745474972547293450909107646980818389284296109497050676972179854234043561802392225885757) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (678382782306873976745474972547293450909107646980818389284296109497050676972179854234043561802392225885757 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (678382782306873976745474972547293450909107646980818389284296109497050676972179854234043561802392225885757 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanP6) / (13 : Rat)) = N3.frac (678382782306873976745474972547293450909107646980818389284296109497050676972179854234043561802392225885757) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((102309783818992614232757620807045721749889566977578939055118238031266631009602849917390586026207846139151050014052481 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (678382782306873976745474972547293450909107646980818389284296109497050676972179854234043561802392225885757 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (1570218955423462143380067922230478591334513099171576800370862434164807510396101477185376470738097724978666426840518041519420789830196917827 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanH0) - ((q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanP6) / (13 : Rat))) = N3.frac (1570218955423462143380067922230478591334513099171576800370862434164807510396101477185376470738097724978666426840518041519420789830196917827) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((102309783818992614232757620807045721749889566977578939055118238031266631009602849917390586026207846139151050014052481 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (678382782306873976745474972547293450909107646980818389284296109497050676972179854234043561802392225885757 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (1570218955423462143380067922231000946076889392133670816099723850122007523284276707345125378742410453999935005328278255062008631844128950717 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanH0) + ((q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanP6) / (13 : Rat))) = N3.frac (1570218955423462143380067922231000946076889392133670816099723850122007523284276707345125378742410453999935005328278255062008631844128950717) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3707742625 : Int) * 34359738368 - (115866957 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS000G007082F01AtanUp - q11EdgeS000G007082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1570218955423462143380067922231000946076889392133670816099723850122007523284276707345125378742410453999935005328278255062008631844128950717 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 455 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (1570218955846961039225852784663555969015003831089339992193960970444524927488872033442755879331859669776034205413039089133719596108167514557 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanH0) + ((q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G007082F01AtanUp - q11EdgeS000G007082F01AtanDown)) = N3.frac (1570218955846961039225852784663555969015003831089339992193960970444524927488872033442755879331859669776034205413039089133719596108167514557) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G007082F01AtanSeries.lo = N3.frac (1570218955423462143380067922230478591334513099171576800370862434164807510396101477185376470738097724978666426840518041519420789830196917827) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_598b7afd22decace
  have hBridge52 : q11EdgeS000G007082F01AtanSeries.hi = N3.frac (1570218955846961039225852784663555969015003831089339992193960970444524927488872033442755879331859669776034205413039089133719596108167514557) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1afa771de8cb6e09
  have hInt53 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1570218955423462143380067922230478591334513099171576800370862434164807510396101477185376470738097724978666426840518041519420789830196917827 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (1570218955423462143380067922230478591334513099171576800370862434164807510396101477185376470738097724978666426840518041519420789830196917827 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanH0) - ((q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanP6) / (13 : Rat))) = q11EdgeS000G007082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1570218955846961039225852784663555969015003831089339992193960970444524927488872033442755879331859669776034205413039089133719596108167514557 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (1570218955846961039225852784663555969015003831089339992193960970444524927488872033442755879331859669776034205413039089133719596108167514557 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanH0) + ((q11EdgeS000G007082F01AtanDown * q11EdgeS000G007082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G007082F01AtanUp - q11EdgeS000G007082F01AtanDown)) = q11EdgeS000G007082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cb831b63d9bc33d0 : q11EdgeS000G007082F01AtanShifted.lo = N3.frac (1570218955423462143380067922230478591334513099171576800370862434164807510396101477185376470738097724978666426840518041519420789830196917827) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G007082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19c9efbcc55cb06b : q11EdgeS000G007082F01AtanShifted.hi = N3.frac (1570218955846961039225852784663555969015003831089339992193960970444524927488872033442755879331859669776034205413039089133719596108167514557) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G007082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F01AtanShifted_exact : atanS q11EdgeS000G007082F01AtanReduced = q11EdgeS000G007082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G007082F01AtanReduced q11EdgeS000G007082F01AtanRatio q11EdgeS000G007082F01AtanIndex q11EdgeS000G007082F01AtanSeries q11EdgeS000G007082F01AtanShifted
    q11EdgeS000G007082F01AtanIndex_exact q11EdgeS000G007082F01AtanRatio_exact q11EdgeS000G007082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F01AtanSeries.lo = N3.frac (1570218955423462143380067922230478591334513099171576800370862434164807510396101477185376470738097724978666426840518041519420789830196917827) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_598b7afd22decace
  have hBridge5 : q11EdgeS000G007082F01AtanSeries.hi = N3.frac (1570218955846961039225852784663555969015003831089339992193960970444524927488872033442755879331859669776034205413039089133719596108167514557) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1afa771de8cb6e09
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (1570218955423462143380067922230478591334513099171576800370862434164807510396101477185376470738097724978666426840518041519420789830196917827 : Int) * 1) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (1570218955423462143380067922230478591334513099171576800370862434164807510396101477185376470738097724978666426840518041519420789830196917827 : Int) * 1 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G007082F01AtanSeries.lo) = N3.frac (1570218955423462143380067922230478591334513099171576800370862434164807510396101477185376470738097724978666426840518041519420789830196917827) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (1570218955846961039225852784663555969015003831089339992193960970444524927488872033442755879331859669776034205413039089133719596108167514557 : Int) * 1) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (1570218955846961039225852784663555969015003831089339992193960970444524927488872033442755879331859669776034205413039089133719596108167514557 : Int) * 1 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G007082F01AtanSeries.hi) = N3.frac (1570218955846961039225852784663555969015003831089339992193960970444524927488872033442755879331859669776034205413039089133719596108167514557) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G007082F01AtanShifted.lo = N3.frac (1570218955423462143380067922230478591334513099171576800370862434164807510396101477185376470738097724978666426840518041519420789830196917827) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_cb831b63d9bc33d0
  have hBridge17 : q11EdgeS000G007082F01AtanShifted.hi = N3.frac (1570218955846961039225852784663555969015003831089339992193960970444524927488872033442755879331859669776034205413039089133719596108167514557) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_19c9efbcc55cb06b
  have hInt18 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1570218955423462143380067922230478591334513099171576800370862434164807510396101477185376470738097724978666426840518041519420789830196917827 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (1570218955423462143380067922230478591334513099171576800370862434164807510396101477185376470738097724978666426840518041519420789830196917827 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G007082F01AtanSeries.lo) = q11EdgeS000G007082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1570218955846961039225852784663555969015003831089339992193960970444524927488872033442755879331859669776034205413039089133719596108167514557 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (1570218955846961039225852784663555969015003831089339992193960970444524927488872033442755879331859669776034205413039089133719596108167514557 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G007082F01AtanSeries.hi) = q11EdgeS000G007082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G007082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_45416a5f5e922bd1 : q11EdgeS000G007082F01AtanPositive.lo = N3.frac (13920945395210117645821273567104177560542801109335214367075052238782301875991502726947491389522099974561449462656892870891596323541232307769318238292386039) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G007082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f01ea1c976b71ff6 : q11EdgeS000G007082F01AtanPositive.hi = N3.frac (13920945395218195246265571255857243916619768057908224226470359446706826843715090525300167841706368891126311198043147152904889271605791527470831491236126473) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G007082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F01AtanPositive_exact : atanP q11EdgeS000G007082F01AtanMagnitude = q11EdgeS000G007082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G007082F01AtanMagnitude q11EdgeS000G007082F01AtanReduced q11EdgeS000G007082F01AtanShifted q11EdgeS000G007082F01AtanPositive
    q11EdgeS000G007082F01AtanReduced_exact q11EdgeS000G007082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F01AtanMagnitude = N3.frac (19532223332189606591669) (65866021950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt7 : (1 : Int) * 65866021950000000000 < (19532223332189606591669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19466357310239606591668 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G007082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G007082F01AtanShifted.lo = N3.frac (1570218955423462143380067922230478591334513099171576800370862434164807510396101477185376470738097724978666426840518041519420789830196917827) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_cb831b63d9bc33d0
  have hBridge24 : q11EdgeS000G007082F01AtanShifted.hi = N3.frac (1570218955846961039225852784663555969015003831089339992193960970444524927488872033442755879331859669776034205413039089133719596108167514557) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_19c9efbcc55cb06b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) - (1570218955846961039225852784663555969015003831089339992193960970444524927488872033442755879331859669776034205413039089133719596108167514557 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) = (13920945395210117645821273567104177560542801109335214367075052238782301875991502726947491389522099974561449462656892870891596323541232307769318238292386039 : Int) * 100000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082F01AtanShifted.hi) = N3.frac (13920945395210117645821273567104177560542801109335214367075052238782301875991502726947491389522099974561449462656892870891596323541232307769318238292386039) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) - (1570218955423462143380067922230478591334513099171576800370862434164807510396101477185376470738097724978666426840518041519420789830196917827 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) = (13920945395218195246265571255857243916619768057908224226470359446706826843715090525300167841706368891126311198043147152904889271605791527470831491236126473 : Int) * 200000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082F01AtanShifted.lo) = N3.frac (13920945395218195246265571255857243916619768057908224226470359446706826843715090525300167841706368891126311198043147152904889271605791527470831491236126473) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G007082F01AtanPositive.lo = N3.frac (13920945395210117645821273567104177560542801109335214367075052238782301875991502726947491389522099974561449462656892870891596323541232307769318238292386039) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_45416a5f5e922bd1
  have hBridge46 : q11EdgeS000G007082F01AtanPositive.hi = N3.frac (13920945395218195246265571255857243916619768057908224226470359446706826843715090525300167841706368891126311198043147152904889271605791527470831491236126473) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f01ea1c976b71ff6
  have hInt47 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (13920945395210117645821273567104177560542801109335214367075052238782301875991502726947491389522099974561449462656892870891596323541232307769318238292386039 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) = (13920945395210117645821273567104177560542801109335214367075052238782301875991502726947491389522099974561449462656892870891596323541232307769318238292386039 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082F01AtanShifted.hi) = q11EdgeS000G007082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (13920945395218195246265571255857243916619768057908224226470359446706826843715090525300167841706368891126311198043147152904889271605791527470831491236126473 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) = (13920945395218195246265571255857243916619768057908224226470359446706826843715090525300167841706368891126311198043147152904889271605791527470831491236126473 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082F01AtanShifted.lo) = q11EdgeS000G007082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G007082F01AtanValue_exact : atanI q11EdgeS000G007082F01AtanArgument = q11EdgeS000G007082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G007082F01AtanArgument q11EdgeS000G007082F01AtanMagnitude q11EdgeS000G007082F01AtanPositive q11EdgeS000G007082F01AtanValue
    q11EdgeS000G007082F01AtanMagnitude_exact q11EdgeS000G007082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F01AtanArgument = N3.frac (19532223332189606591669) (65866021950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt7 : (0 : Int) * 65866021950000000000 ≤ (19532223332189606591669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19532223332189606591669 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G007082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082F01AtanPositive.lo = N3.frac (13920945395210117645821273567104177560542801109335214367075052238782301875991502726947491389522099974561449462656892870891596323541232307769318238292386039) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_45416a5f5e922bd1
  have hBridge10 : q11EdgeS000G007082F01AtanPositive.hi = N3.frac (13920945395218195246265571255857243916619768057908224226470359446706826843715090525300167841706368891126311198043147152904889271605791527470831491236126473) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f01ea1c976b71ff6
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1723401097607 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) ≤ (13920945395210117645821273567104177560542801109335214367075052238782301875991502726947491389522099974561449462656892870891596323541232307769318238292386039 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8682450632490322315685781412483514344479781339373577397537064743124104124710206536134864159024982827450523992476330434161429691939570094626028367867019264 rfl
  have hInt13 : (13920945395210117645821273567104177560542801109335214367075052238782301875991502726947491389522099974561449462656892870891596323541232307769318238292386039 : Int) * 1099511627776 < ((1723401097607 : Int)+1) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 198964931717471842515794902163611374367813900470238256049015449500650848452773459586781858607797069111039534475237487121140330402266705373971632132980735 rfl
  have hBridge14 : (rdn q11EdgeS000G007082F01AtanPositive.lo) = N3.frac (1723401097607) 1099511627776 := root129_rdn_cert (1723401097607 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1723401097609 : Int)-1) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) < (13920945395218195246265571255857243916619768057908224226470359446706826843715090525300167841706368891126311198043147152904889271605791527470831491236126473 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8682450681316420735482801979363147792093936982960876984631118363815230549150563807803365294143259889805586177410650309284196059556978889234896705235714047 rfl
  have hInt17 : (13920945395218195246265571255857243916619768057908224226470359446706826843715090525300167841706368891126311198043147152904889271605791527470831491236126473 : Int) * 1099511627776 ≤ (1723401097609 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 198964882891373422718774335283977926753658256882938668954961828809524424012416187918280723489520006755977349540917611998373962784857910765103294764285952 rfl
  have hBridge18 : (rup q11EdgeS000G007082F01AtanPositive.hi) = N3.frac (1723401097609) 1099511627776 := root129_rup_cert (1723401097609 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G007082F01AtanValue.lo = N3.frac (1723401097607) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G007082F01AtanValue.hi = N3.frac (1723401097609) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1723401097607 : Int) * 1099511627776 = (1723401097607 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G007082F01AtanPositive.lo) = q11EdgeS000G007082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1723401097609 : Int) * 1099511627776 = (1723401097609 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G007082F01AtanPositive.hi) = q11EdgeS000G007082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G007082F01 : EV := ⟨⟨((98755269341 : Rat) / 68719476736), ((395021077365 : Rat) / 274877906944)⟩, ⟨((2996389666367 : Rat) / 2199023255552), ((2996389666369 : Rat) / 2199023255552)⟩, ⟨((1723401097607 : Rat) / 1099511627776), ((1723401097609 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G007082F01AtU_exact : edge q11EdgeS000G007082F01U q11EdgeS000G007082Y = q11EdgeS000G007082F01 := by
  refine q11Edge082_exact q11EdgeS000G007082F01U q11EdgeS000G007082Y q11EdgeS000G007082F01LogArgument q11EdgeS000G007082F01AtanArgument q11EdgeS000G007082F01LogValue q11EdgeS000G007082F01AtanValue q11EdgeS000G007082F01
    q11EdgeS000G007082F01LogArgument_exact q11EdgeS000G007082F01AtanArgument_exact q11EdgeS000G007082F01LogValue_exact q11EdgeS000G007082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F01U = N3.frac (19532223332189606591669) (5000165455763525405000) := rfl
  have hBridge5 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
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
  have hInt17 : 0 < (5000165455763525405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000165455763525404999 rfl
  have hInt18 : (0 : Int) * 5000165455763525405000 ≤ (19532223332189606591669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19532223332189606591669 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G007082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000033091152705081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000033091152705080 rfl
  have hInt22 : (0 : Int) * 1000033091152705081 ≤ (13173204390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13173204390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G007082F01LogValue.lo = N3.frac (2996389666367) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G007082F01LogValue.hi = N3.frac (2996389666369) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2996389666367 : Int) * (2199023255552 : Int) = (2996389666367 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F01LogValue.lo) = N3.frac (2996389666367) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2996389666369 : Int) * (2199023255552 : Int) = (2996389666369 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F01LogValue.hi) = N3.frac (2996389666369) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G007082F01AtanValue.lo = N3.frac (1723401097607) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G007082F01AtanValue.hi = N3.frac (1723401097609) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2996389666367 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797366410815 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F01LogValue.lo) - (1 : Rat)) = N3.frac (797366410815) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2199096023766351495591951859712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19532223332189606591669 : Int) * (797366410815 : Int) * (2199096023766351495591951859712000 : Int) = (3114867762725005212609195162100047 : Int) * 5000165455763525405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F01LogValue.lo) - (1 : Rat))) = N3.frac (3114867762725005212609195162100047) (2199096023766351495591951859712000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13173204390000000 : Int) * (1723401097607 : Int) * (8590218842837310529656061952 : Int) = (177364960193182428865078125 : Int) * 1000033091152705081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G007082Y * q11EdgeS000G007082F01AtanValue.lo) = N3.frac (177364960193182428865078125) (8590218842837310529656061952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2199096023766351495591951859712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2199096023766351495591951859712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3114867762725005212609195162100047 : Int) * 8590218842837310529656061952 + (177364960193182428865078125 : Int) * 2199096023766351495591951859712000) * (2199096023766351495591951859712000 : Int) = (3160273192534459914398655162100047 : Int) * 2199096023766351495591951859712000 * 8590218842837310529656061952 := rfl
  have hBridge57 : ((q11EdgeS000G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F01AtanValue.lo)) = N3.frac (3160273192534459914398655162100047) (2199096023766351495591951859712000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2996389666369 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797366410817 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F01LogValue.hi) - (1 : Rat)) = N3.frac (797366410817) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19532223332189606591669 : Int) * (797366410817 : Int) * (10995480118831757477959759298560000 : Int) = (15574338813664090509710355023683573 : Int) * 5000165455763525405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F01LogValue.hi) - (1 : Rat))) = N3.frac (15574338813664090509710355023683573) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13173204390000000 : Int) * (1723401097609 : Int) * (8590218842837310529656061952 : Int) = (177364960193388260183671875 : Int) * 1000033091152705081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G007082Y * q11EdgeS000G007082F01AtanValue.hi) = N3.frac (177364960193388260183671875) (8590218842837310529656061952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15574338813664090509710355023683573 : Int) * 8590218842837310529656061952 + (177364960193388260183671875 : Int) * 10995480118831757477959759298560000) * (10995480118831757477959759298560000 : Int) = (15801365962711627482745455023683573 : Int) * 10995480118831757477959759298560000 * 8590218842837310529656061952 := rfl
  have hBridge77 : ((q11EdgeS000G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F01AtanValue.hi)) = N3.frac (15801365962711627482745455023683573) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2199096023766351495591951859712000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1580084309456 : Int) * 2199096023766351495591951859712000 ≤ (3160273192534459914398655162100047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129404252504875261697312499433472 rfl
  have hInt80 : (3160273192534459914398655162100047 : Int) * 1099511627776 < ((1580084309456 : Int)+1) * 2199096023766351495591951859712000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2069691771261476233894639360278527 rfl
  have hBridge81 : (rdn ((q11EdgeS000G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F01AtanValue.lo))) = N3.frac (1580084309456) 1099511627776 := root129_rdn_cert (1580084309456 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995480118831757477959759298560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1580084309460 : Int)-1) * 10995480118831757477959759298560000 < (15801365962711627482745455023683573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10902076074186923101090167702683647 rfl
  have hInt84 : (15801365962711627482745455023683573 : Int) * 1099511627776 ≤ (1580084309460 : Int) * 10995480118831757477959759298560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93404044644834376869591595876352 rfl
  have hBridge85 : (rup ((q11EdgeS000G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F01AtanValue.hi))) = N3.frac (1580084309460) 1099511627776 := root129_rup_cert (1580084309460 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G007082F01.g.lo = N3.frac (98755269341) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1580084309456 : Int) * 68719476736 = (98755269341 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F01AtanValue.lo))) = q11EdgeS000G007082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G007082F01.g.hi = N3.frac (395021077365) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1580084309460 : Int) * 274877906944 = (395021077365 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F01AtanValue.hi))) = q11EdgeS000G007082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G007082F01.l.lo = N3.frac (2996389666367) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2996389666367 : Int) * 2199023255552 = (2996389666367 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F01LogValue.lo) = q11EdgeS000G007082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G007082F01.l.hi = N3.frac (2996389666369) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2996389666369 : Int) * 2199023255552 = (2996389666369 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F01LogValue.hi) = q11EdgeS000G007082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G007082F01.a.lo = N3.frac (1723401097607) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1723401097607 : Int) * 1099511627776 = (1723401097607 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G007082F01AtanValue.lo = q11EdgeS000G007082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G007082F01.a.hi = N3.frac (1723401097609) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1723401097609 : Int) * 1099511627776 = (1723401097609 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G007082F01AtanValue.hi = q11EdgeS000G007082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G007082F01_exact : edge (q11EdgeS000G007082X + frequencyEdge 1) q11EdgeS000G007082Y = q11EdgeS000G007082F01 := by
  rw [q11EdgeS000G007082F01U_exact]
  exact q11EdgeS000G007082F01AtU_exact

end Li2Lean.P0.Q11Data
end
