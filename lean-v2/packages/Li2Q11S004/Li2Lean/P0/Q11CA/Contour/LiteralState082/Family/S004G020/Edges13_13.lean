/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G020.Coordinates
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
def q11EdgeS004G020082F04U : Rat := ((37827671250151032905789 : Rat) / 5757660409708729805000)
def q11EdgeS004G020082F04LogArgument : Rat := ((1450798946982270758568262338671131068949712521 : Rat) / 33150653393527298359355878426495338025000000)
def q11EdgeS004G020082F04AtanArgument : Rat := ((37827671250151032905789 : Rat) / 4457155457550000000000)
theorem q11EdgeS004G020082F04U_exact : q11EdgeS004G020082X + frequencyEdge 4 = q11EdgeS004G020082F04U := by
  have hBridge1 : q11EdgeS004G020082X = N3.frac (11918199406461748783289) (5757660409708729805000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11918199406461748783289 : Int) * 2 + (9 : Int) * 5757660409708729805000) * (5757660409708729805000 : Int) = (37827671250151032905789 : Int) * 5757660409708729805000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G020082X + frequencyEdge 4) = N3.frac (37827671250151032905789) (5757660409708729805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G020082F04U = N3.frac (37827671250151032905789) (5757660409708729805000) := rfl
  have hInt9 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37827671250151032905789 : Int) * 5757660409708729805000 = (37827671250151032905789 : Int) * 5757660409708729805000 := rfl
  have hBridge12 : (q11EdgeS004G020082X + frequencyEdge 4) = q11EdgeS004G020082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G020082F04LogArgument_exact : q11EdgeS004G020082F04U ^ 2 + q11EdgeS004G020082Y ^ 2 = q11EdgeS004G020082F04LogArgument := by
  have hBridge1 : q11EdgeS004G020082F04U = N3.frac (37827671250151032905789) (5757660409708729805000) := rfl
  have hInt2 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37827671250151032905789 : Int) * (37827671250151032905789 : Int) * (33150653393527298359355878426495338025000000 : Int) = (1430932712209503008716259838671131068949712521 : Int) * 5757660409708729805000 * 5757660409708729805000 := rfl
  have hBridge6 : (q11EdgeS004G020082F04U * q11EdgeS004G020082F04U) = N3.frac (1430932712209503008716259838671131068949712521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F04U ^ 2) = (q11EdgeS004G020082F04U * q11EdgeS004G020082F04U) := pow_two q11EdgeS004G020082F04U
  have hBridge8 : (q11EdgeS004G020082F04U ^ 2) = N3.frac (1430932712209503008716259838671131068949712521) (33150653393527298359355878426495338025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt10 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1326026135741091934374235137059813521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (891431091510000000 : Int) * (891431091510000000 : Int) * (1326026135741091934374235137059813521 : Int) = (794649390910709994080100000000000000 : Int) * 1151532081941745961 * 1151532081941745961 := rfl
  have hBridge14 : (q11EdgeS004G020082Y * q11EdgeS004G020082Y) = N3.frac (794649390910709994080100000000000000) (1326026135741091934374235137059813521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G020082Y ^ 2) = (q11EdgeS004G020082Y * q11EdgeS004G020082Y) := pow_two q11EdgeS004G020082Y
  have hBridge16 : (q11EdgeS004G020082Y ^ 2) = N3.frac (794649390910709994080100000000000000) (1326026135741091934374235137059813521) := hBridge15.trans hBridge14
  have hInt17 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1326026135741091934374235137059813521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1430932712209503008716259838671131068949712521 : Int) * 1326026135741091934374235137059813521 + (794649390910709994080100000000000000 : Int) * 33150653393527298359355878426495338025000000) * (33150653393527298359355878426495338025000000 : Int) = (1450798946982270758568262338671131068949712521 : Int) * 33150653393527298359355878426495338025000000 * 1326026135741091934374235137059813521 := rfl
  have hBridge21 : ((q11EdgeS004G020082F04U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = N3.frac (1450798946982270758568262338671131068949712521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G020082F04LogArgument = N3.frac (1450798946982270758568262338671131068949712521) (33150653393527298359355878426495338025000000) := rfl
  have hInt23 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1450798946982270758568262338671131068949712521 : Int) * 33150653393527298359355878426495338025000000 = (1450798946982270758568262338671131068949712521 : Int) * 33150653393527298359355878426495338025000000 := rfl
  have hBridge26 : ((q11EdgeS004G020082F04U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = q11EdgeS004G020082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G020082F04AtanArgument_exact : q11EdgeS004G020082F04U / q11EdgeS004G020082Y = q11EdgeS004G020082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G020082F04U = N3.frac (37827671250151032905789) (5757660409708729805000) := rfl
  have hBridge2 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (891431091510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (37827671250151032905789 : Int) * 1151532081941745961 * (4457155457550000000000 : Int) = (37827671250151032905789 : Int) * 5757660409708729805000 * (891431091510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G020082F04U / q11EdgeS004G020082Y) = N3.frac (37827671250151032905789) (4457155457550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G020082F04AtanArgument = N3.frac (37827671250151032905789) (4457155457550000000000) := rfl
  have hInt10 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (37827671250151032905789 : Int) * 4457155457550000000000 = (37827671250151032905789 : Int) * 4457155457550000000000 := rfl
  have hBridge13 : (q11EdgeS004G020082F04U / q11EdgeS004G020082Y) = q11EdgeS004G020082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G020082F04LogK : Int := 6
def q11EdgeS004G020082F04LogDown : Rat := ((23495517405 : Rat) / 34359738368)
def q11EdgeS004G020082F04LogUp : Rat := ((751856556961 : Rat) / 1099511627776)
def q11EdgeS004G020082F04LogY : Rat := ((-10864220963 : Rat) / 57855255773)
theorem q11EdgeS004G020082F04LogK_exact : logRed q11EdgeS004G020082F04LogArgument = q11EdgeS004G020082F04LogK := by
  have hBridge1 : q11EdgeS004G020082F04LogArgument = N3.frac (1450798946982270758568262338671131068949712521) (33150653393527298359355878426495338025000000) := rfl
  have hInt2 : (33150653393527298359355878426495338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8984945364202233498097059238330111704010119 : Int) * 1450798946982270758568262338671131068949712521 + (393215455464386168394055981089325152266748877 : Int) * 33150653393527298359355878426495338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G020082F04LogArgument.num = (1450798946982270758568262338671131068949712521 : Int) ∧ q11EdgeS004G020082F04LogArgument.den = (33150653393527298359355878426495338025000000 : Nat) := N3.canonical hInt2 (-8984945364202233498097059238330111704010119) (393215455464386168394055981089325152266748877) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1450798946982270758568262338671131068949712521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1450798946982270758568262338671131068949712521 : Nat) < 2 ^ (150 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1450798946982270758568262338671131068949712521 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 33150653393527298359355878426495338025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (33150653393527298359355878426495338025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 33150653393527298359355878426495338025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2121641817185747094998776219295701633600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1450798946982270758568262338671131068949712521 : Int) * 1 * (2121641817185747094998776219295701633600000000 : Int) = (1450798946982270758568262338671131068949712521 : Int) * 33150653393527298359355878426495338025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS004G020082F04LogArgument / pow2z (6 : Int)) = N3.frac (1450798946982270758568262338671131068949712521) (2121641817185747094998776219295701633600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2121641817185747094998776219295701633600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2121641817185747094998776219295701633599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1450798946982270758568262338671131068949712521 : Int) * 3 ≤ (4 : Int) * 2121641817185747094998776219295701633600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4134170427796176104290317861169413327550862437 rfl
  have hBridge42 : (q11EdgeS004G020082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2121641817185747094998776219295701633600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2121641817185747094998776219295701633599999999 rfl
  have hInt45 : (2 : Int) * 2121641817185747094998776219295701633600000000 ≤ (1450798946982270758568262338671131068949712521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109113206575318085707234577421989939649137563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G020082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 144 = 6 := rfl
  have he : (Nat.log2 q11EdgeS004G020082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G020082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1450798946982270758568262338671131068949712521 : Int) - (Nat.log2 33150653393527298359355878426495338025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G020082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS004G020082F04LogDown_exact : rdn (q11EdgeS004G020082F04LogArgument / pow2z q11EdgeS004G020082F04LogK) = q11EdgeS004G020082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G020082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G020082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F04LogArgument = N3.frac (1450798946982270758568262338671131068949712521) (33150653393527298359355878426495338025000000) := rfl
  have hInt10 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2121641817185747094998776219295701633600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1450798946982270758568262338671131068949712521 : Int) * 1 * (2121641817185747094998776219295701633600000000 : Int) = (1450798946982270758568262338671131068949712521 : Int) * 33150653393527298359355878426495338025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F04LogArgument / pow2z q11EdgeS004G020082F04LogK) = N3.frac (1450798946982270758568262338671131068949712521) (2121641817185747094998776219295701633600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2121641817185747094998776219295701633600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (751856556960 : Int) * 2121641817185747094998776219295701633600000000 ≤ (1450798946982270758568262338671131068949712521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 549677135054499550899767994001854795958583296 rfl
  have hInt18 : (1450798946982270758568262338671131068949712521 : Int) * 1099511627776 < ((751856556960 : Int)+1) * 2121641817185747094998776219295701633600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1571964682131247544099008225293846837641416703 rfl
  have hBridge19 : (rdn (q11EdgeS004G020082F04LogArgument / pow2z q11EdgeS004G020082F04LogK)) = N3.frac (751856556960) 1099511627776 := root129_rdn_cert (751856556960 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082F04LogDown = N3.frac (23495517405) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751856556960 : Int) * 34359738368 = (23495517405 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G020082F04LogArgument / pow2z q11EdgeS004G020082F04LogK)) = q11EdgeS004G020082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082F04LogUp_exact : rup (q11EdgeS004G020082F04LogArgument / pow2z q11EdgeS004G020082F04LogK) = q11EdgeS004G020082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G020082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G020082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F04LogArgument = N3.frac (1450798946982270758568262338671131068949712521) (33150653393527298359355878426495338025000000) := rfl
  have hInt10 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2121641817185747094998776219295701633600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1450798946982270758568262338671131068949712521 : Int) * 1 * (2121641817185747094998776219295701633600000000 : Int) = (1450798946982270758568262338671131068949712521 : Int) * 33150653393527298359355878426495338025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F04LogArgument / pow2z q11EdgeS004G020082F04LogK) = N3.frac (1450798946982270758568262338671131068949712521) (2121641817185747094998776219295701633600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2121641817185747094998776219295701633600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((751856556961 : Int)-1) * 2121641817185747094998776219295701633600000000 < (1450798946982270758568262338671131068949712521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549677135054499550899767994001854795958583295 rfl
  have hInt18 : (1450798946982270758568262338671131068949712521 : Int) * 1099511627776 ≤ (751856556961 : Int) * 2121641817185747094998776219295701633600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1571964682131247544099008225293846837641416704 rfl
  have hBridge19 : (rup (q11EdgeS004G020082F04LogArgument / pow2z q11EdgeS004G020082F04LogK)) = N3.frac (751856556961) 1099511627776 := root129_rup_cert (751856556961 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082F04LogUp = N3.frac (751856556961) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751856556961 : Int) * 1099511627776 = (751856556961 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G020082F04LogArgument / pow2z q11EdgeS004G020082F04LogK)) = q11EdgeS004G020082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082F04LogY_exact : logCoordinate q11EdgeS004G020082F04LogDown = q11EdgeS004G020082F04LogY := by
  have hBridge1 : q11EdgeS004G020082F04LogDown = N3.frac (23495517405) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((23495517405 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-10864220963 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS004G020082F04LogDown - (1 : Rat)) = N3.frac (-10864220963) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((23495517405 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (57855255773 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS004G020082F04LogDown + (1 : Rat)) = N3.frac (57855255773) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-10864220963 : Int) * 34359738368 * (57855255773 : Int) = (-10864220963 : Int) * 34359738368 * (57855255773 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G020082F04LogDown - (1 : Rat)) / (q11EdgeS004G020082F04LogDown + (1 : Rat))) = N3.frac (-10864220963) (57855255773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G020082F04LogDown = ((q11EdgeS004G020082F04LogDown - (1 : Rat)) / (q11EdgeS004G020082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G020082F04LogDown = N3.frac (-10864220963) (57855255773) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G020082F04LogY = N3.frac (-10864220963) (57855255773) := rfl
  have hInt23 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-10864220963 : Int) * 57855255773 = (-10864220963 : Int) * 57855255773 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G020082F04LogDown = q11EdgeS004G020082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G020082F04LogH0 : Rat := ((210483405103580365127302727762953537052273948653522459655760311364077436201205496199374380909125564382284021076 : Rat) / 207985652961880204049994430215741839649418477266516546750946202915176870874718047953604518564337206305058581255)
def q11EdgeS004G020082F04LogH1 : Rat := ((21161778294175662442077795640968376635376458284847891226975320586672645040741871352241509 : Rat) / 62136636682395759364238986031016351069719463395144557500730911799817989583051473849654095)
def q11EdgeS004G020082F04LogH2 : Rat := ((3808871694464676713544191285837516045889869357954277633778936482976 : Rat) / 18563595917395757914379189052280942877824313499697791739626860660055)
def q11EdgeS004G020082F04LogH3 : Rat := ((162927144445882504269725071837170120489766697 : Rat) / 1109191329893736608724051248709570408378338259)
def q11EdgeS004G020082F04LogH4 : Rat := ((37881818500347745929140 : Rat) / 331375831435365732925371)
def q11EdgeS004G020082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082F04LogP1 : Rat := ((118031297132888647369 : Rat) / 3347230620559249827529)
def q11EdgeS004G020082F04LogP2 : Rat := ((13931387102872247828736807785562430622161 : Rat) / 11203952827209460694182335845551216246245841)
def q11EdgeS004G020082F04LogP3 : Rat := ((1644339690612407024605863963339013115332519385099880405744409 : Rat) / 37502213974536884675513513236931197732978411110500589372983556889)
def q11EdgeS004G020082F04LogP4 : Rat := ((194083546610075202706783754147611331136450706984870654579793564851514409544309921 : Rat) / 125528558954334867402503002082861315292362552313423348486325074343066645622326209797281)
def q11EdgeS004G020082F04LogP5 : Rat := ((22907932758538629428610756155644675474991674279051730760055246086208250085072410161153586072217247849 : Rat) / 420173036286626674848473596395438059897815105588922316668578187707428021969127369603241451645125669303148649)
def q11EdgeS004G020082F04LogP6 : Rat := ((2703853018123306454363499807104695651785269737416626893183929239891445517750102430090688545041408791188597770365434759281 : Rat) / 1406416052991949600637226908634551523396419883606029380318937031328292149910126335414443142613060233031373344215748951569899358321)
theorem q11EdgeS004G020082F04LogH6_exact : hsum (q11EdgeS004G020082F04LogY ^ 2) 6 0 = q11EdgeS004G020082F04LogH6 := by
  have hBridge1 : q11EdgeS004G020082F04LogY = N3.frac (-10864220963) (57855255773) := rfl
  have hInt2 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10864220963 : Int) * (-10864220963 : Int) * (3347230620559249827529 : Int) = (118031297132888647369 : Int) * 57855255773 * 57855255773 := rfl
  have hBridge6 : (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) = N3.frac (118031297132888647369) (3347230620559249827529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F04LogY ^ 2) = (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) := pow_two q11EdgeS004G020082F04LogY
  have hBridge8 : (q11EdgeS004G020082F04LogY ^ 2) = N3.frac (118031297132888647369) (3347230620559249827529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G020082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G020082F04LogH5_exact : hsum (q11EdgeS004G020082F04LogY ^ 2) 5 1 = q11EdgeS004G020082F04LogH5 := by
  have hBridge1 : q11EdgeS004G020082F04LogY = N3.frac (-10864220963) (57855255773) := rfl
  have hInt2 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10864220963 : Int) * (-10864220963 : Int) * (3347230620559249827529 : Int) = (118031297132888647369 : Int) * 57855255773 * 57855255773 := rfl
  have hBridge6 : (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) = N3.frac (118031297132888647369) (3347230620559249827529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F04LogY ^ 2) = (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) := pow_two q11EdgeS004G020082F04LogY
  have hBridge8 : (q11EdgeS004G020082F04LogY ^ 2) = N3.frac (118031297132888647369) (3347230620559249827529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (118031297132888647369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3347230620559249827529 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G020082F04LogY ^ 2) * q11EdgeS004G020082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082F04LogY ^ 2) * q11EdgeS004G020082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082F04LogY ^ 2) * q11EdgeS004G020082F04LogH6)) = q11EdgeS004G020082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F04LogY ^ 2) 5 0 q11EdgeS004G020082F04LogH6 q11EdgeS004G020082F04LogH5 q11EdgeS004G020082F04LogH6_exact hBridge32
theorem q11EdgeS004G020082F04LogH4_exact : hsum (q11EdgeS004G020082F04LogY ^ 2) 4 2 = q11EdgeS004G020082F04LogH4 := by
  have hBridge1 : q11EdgeS004G020082F04LogY = N3.frac (-10864220963) (57855255773) := rfl
  have hInt2 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10864220963 : Int) * (-10864220963 : Int) * (3347230620559249827529 : Int) = (118031297132888647369 : Int) * 57855255773 * 57855255773 := rfl
  have hBridge6 : (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) = N3.frac (118031297132888647369) (3347230620559249827529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F04LogY ^ 2) = (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) := pow_two q11EdgeS004G020082F04LogY
  have hBridge8 : (q11EdgeS004G020082F04LogY ^ 2) = N3.frac (118031297132888647369) (3347230620559249827529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F04LogH4 = N3.frac (37881818500347745929140) (331375831435365732925371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36819536826151748102819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (118031297132888647369 : Int) * (1 : Int) * (36819536826151748102819 : Int) = (118031297132888647369 : Int) * 3347230620559249827529 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G020082F04LogY ^ 2) * q11EdgeS004G020082F04LogH5) = N3.frac (118031297132888647369) (36819536826151748102819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36819536826151748102819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (331375831435365732925371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36819536826151748102819 + (118031297132888647369 : Int) * 9) * (331375831435365732925371 : Int) = (37881818500347745929140 : Int) * 9 * 36819536826151748102819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082F04LogY ^ 2) * q11EdgeS004G020082F04LogH5)) = N3.frac (37881818500347745929140) (331375831435365732925371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (331375831435365732925371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (331375831435365732925371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37881818500347745929140 : Int) * 331375831435365732925371 = (37881818500347745929140 : Int) * 331375831435365732925371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082F04LogY ^ 2) * q11EdgeS004G020082F04LogH5)) = q11EdgeS004G020082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F04LogY ^ 2) 4 1 q11EdgeS004G020082F04LogH5 q11EdgeS004G020082F04LogH4 q11EdgeS004G020082F04LogH5_exact hBridge32
theorem q11EdgeS004G020082F04LogH3_exact : hsum (q11EdgeS004G020082F04LogY ^ 2) 3 3 = q11EdgeS004G020082F04LogH3 := by
  have hBridge1 : q11EdgeS004G020082F04LogY = N3.frac (-10864220963) (57855255773) := rfl
  have hInt2 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10864220963 : Int) * (-10864220963 : Int) * (3347230620559249827529 : Int) = (118031297132888647369 : Int) * 57855255773 * 57855255773 := rfl
  have hBridge6 : (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) = N3.frac (118031297132888647369) (3347230620559249827529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F04LogY ^ 2) = (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) := pow_two q11EdgeS004G020082F04LogY
  have hBridge8 : (q11EdgeS004G020082F04LogY ^ 2) = N3.frac (118031297132888647369) (3347230620559249827529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F04LogH3 = N3.frac (162927144445882504269725071837170120489766697) (1109191329893736608724051248709570408378338259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F04LogH4 = N3.frac (37881818500347745929140) (331375831435365732925371) := rfl
  have hInt19 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (331375831435365732925371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1109191329893736608724051248709570408378338259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (118031297132888647369 : Int) * (37881818500347745929140 : Int) * (1109191329893736608724051248709570408378338259 : Int) = (4471240175348703023432036307231490721432660 : Int) * 3347230620559249827529 * 331375831435365732925371 := rfl
  have hBridge23 : ((q11EdgeS004G020082F04LogY ^ 2) * q11EdgeS004G020082F04LogH4) = N3.frac (4471240175348703023432036307231490721432660) (1109191329893736608724051248709570408378338259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1109191329893736608724051248709570408378338259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1109191329893736608724051248709570408378338259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1109191329893736608724051248709570408378338259 + (4471240175348703023432036307231490721432660 : Int) * 7) * (1109191329893736608724051248709570408378338259 : Int) = (162927144445882504269725071837170120489766697 : Int) * 7 * 1109191329893736608724051248709570408378338259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082F04LogY ^ 2) * q11EdgeS004G020082F04LogH4)) = N3.frac (162927144445882504269725071837170120489766697) (1109191329893736608724051248709570408378338259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1109191329893736608724051248709570408378338259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1109191329893736608724051248709570408378338259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (162927144445882504269725071837170120489766697 : Int) * 1109191329893736608724051248709570408378338259 = (162927144445882504269725071837170120489766697 : Int) * 1109191329893736608724051248709570408378338259 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082F04LogY ^ 2) * q11EdgeS004G020082F04LogH4)) = q11EdgeS004G020082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F04LogY ^ 2) 3 2 q11EdgeS004G020082F04LogH4 q11EdgeS004G020082F04LogH3 q11EdgeS004G020082F04LogH4_exact hBridge32
theorem q11EdgeS004G020082F04LogH2_exact : hsum (q11EdgeS004G020082F04LogY ^ 2) 2 4 = q11EdgeS004G020082F04LogH2 := by
  have hBridge1 : q11EdgeS004G020082F04LogY = N3.frac (-10864220963) (57855255773) := rfl
  have hInt2 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10864220963 : Int) * (-10864220963 : Int) * (3347230620559249827529 : Int) = (118031297132888647369 : Int) * 57855255773 * 57855255773 := rfl
  have hBridge6 : (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) = N3.frac (118031297132888647369) (3347230620559249827529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F04LogY ^ 2) = (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) := pow_two q11EdgeS004G020082F04LogY
  have hBridge8 : (q11EdgeS004G020082F04LogY ^ 2) = N3.frac (118031297132888647369) (3347230620559249827529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F04LogH2 = N3.frac (3808871694464676713544191285837516045889869357954277633778936482976) (18563595917395757914379189052280942877824313499697791739626860660055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F04LogH3 = N3.frac (162927144445882504269725071837170120489766697) (1109191329893736608724051248709570408378338259) := rfl
  have hInt19 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1109191329893736608724051248709570408378338259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3712719183479151582875837810456188575564862699939558347925372132011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (118031297132888647369 : Int) * (162927144445882504269725071837170120489766697 : Int) * (3712719183479151582875837810456188575564862699939558347925372132011 : Int) = (19230502197105026133670695076265494065001331602943857170712870193 : Int) * 3347230620559249827529 * 1109191329893736608724051248709570408378338259 := rfl
  have hBridge23 : ((q11EdgeS004G020082F04LogY ^ 2) * q11EdgeS004G020082F04LogH3) = N3.frac (19230502197105026133670695076265494065001331602943857170712870193) (3712719183479151582875837810456188575564862699939558347925372132011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3712719183479151582875837810456188575564862699939558347925372132011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18563595917395757914379189052280942877824313499697791739626860660055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3712719183479151582875837810456188575564862699939558347925372132011 + (19230502197105026133670695076265494065001331602943857170712870193 : Int) * 5) * (18563595917395757914379189052280942877824313499697791739626860660055 : Int) = (3808871694464676713544191285837516045889869357954277633778936482976 : Int) * 5 * 3712719183479151582875837810456188575564862699939558347925372132011 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082F04LogY ^ 2) * q11EdgeS004G020082F04LogH3)) = N3.frac (3808871694464676713544191285837516045889869357954277633778936482976) (18563595917395757914379189052280942877824313499697791739626860660055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18563595917395757914379189052280942877824313499697791739626860660055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18563595917395757914379189052280942877824313499697791739626860660055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3808871694464676713544191285837516045889869357954277633778936482976 : Int) * 18563595917395757914379189052280942877824313499697791739626860660055 = (3808871694464676713544191285837516045889869357954277633778936482976 : Int) * 18563595917395757914379189052280942877824313499697791739626860660055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082F04LogY ^ 2) * q11EdgeS004G020082F04LogH3)) = q11EdgeS004G020082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F04LogY ^ 2) 2 3 q11EdgeS004G020082F04LogH3 q11EdgeS004G020082F04LogH2 q11EdgeS004G020082F04LogH3_exact hBridge32
theorem q11EdgeS004G020082F04LogH1_exact : hsum (q11EdgeS004G020082F04LogY ^ 2) 1 5 = q11EdgeS004G020082F04LogH1 := by
  have hBridge1 : q11EdgeS004G020082F04LogY = N3.frac (-10864220963) (57855255773) := rfl
  have hInt2 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10864220963 : Int) * (-10864220963 : Int) * (3347230620559249827529 : Int) = (118031297132888647369 : Int) * 57855255773 * 57855255773 := rfl
  have hBridge6 : (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) = N3.frac (118031297132888647369) (3347230620559249827529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F04LogY ^ 2) = (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) := pow_two q11EdgeS004G020082F04LogY
  have hBridge8 : (q11EdgeS004G020082F04LogY ^ 2) = N3.frac (118031297132888647369) (3347230620559249827529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F04LogH1 = N3.frac (21161778294175662442077795640968376635376458284847891226975320586672645040741871352241509) (62136636682395759364238986031016351069719463395144557500730911799817989583051473849654095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F04LogH2 = N3.frac (3808871694464676713544191285837516045889869357954277633778936482976) (18563595917395757914379189052280942877824313499697791739626860660055) := rfl
  have hInt19 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18563595917395757914379189052280942877824313499697791739626860660055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62136636682395759364238986031016351069719463395144557500730911799817989583051473849654095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (118031297132888647369 : Int) * (3808871694464676713544191285837516045889869357954277633778936482976 : Int) * (62136636682395759364238986031016351069719463395144557500730911799817989583051473849654095 : Int) = (449566066710409320664800297296259612136637153133038726731683320066648513058046735690144 : Int) * 3347230620559249827529 * 18563595917395757914379189052280942877824313499697791739626860660055 := rfl
  have hBridge23 : ((q11EdgeS004G020082F04LogY ^ 2) * q11EdgeS004G020082F04LogH2) = N3.frac (449566066710409320664800297296259612136637153133038726731683320066648513058046735690144) (62136636682395759364238986031016351069719463395144557500730911799817989583051473849654095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62136636682395759364238986031016351069719463395144557500730911799817989583051473849654095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62136636682395759364238986031016351069719463395144557500730911799817989583051473849654095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62136636682395759364238986031016351069719463395144557500730911799817989583051473849654095 + (449566066710409320664800297296259612136637153133038726731683320066648513058046735690144 : Int) * 3) * (62136636682395759364238986031016351069719463395144557500730911799817989583051473849654095 : Int) = (21161778294175662442077795640968376635376458284847891226975320586672645040741871352241509 : Int) * 3 * 62136636682395759364238986031016351069719463395144557500730911799817989583051473849654095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082F04LogY ^ 2) * q11EdgeS004G020082F04LogH2)) = N3.frac (21161778294175662442077795640968376635376458284847891226975320586672645040741871352241509) (62136636682395759364238986031016351069719463395144557500730911799817989583051473849654095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62136636682395759364238986031016351069719463395144557500730911799817989583051473849654095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62136636682395759364238986031016351069719463395144557500730911799817989583051473849654095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21161778294175662442077795640968376635376458284847891226975320586672645040741871352241509 : Int) * 62136636682395759364238986031016351069719463395144557500730911799817989583051473849654095 = (21161778294175662442077795640968376635376458284847891226975320586672645040741871352241509 : Int) * 62136636682395759364238986031016351069719463395144557500730911799817989583051473849654095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082F04LogY ^ 2) * q11EdgeS004G020082F04LogH2)) = q11EdgeS004G020082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F04LogY ^ 2) 1 4 q11EdgeS004G020082F04LogH2 q11EdgeS004G020082F04LogH1 q11EdgeS004G020082F04LogH2_exact hBridge32
theorem q11EdgeS004G020082F04LogH0_exact : hsum (q11EdgeS004G020082F04LogY ^ 2) 0 6 = q11EdgeS004G020082F04LogH0 := by
  have hBridge1 : q11EdgeS004G020082F04LogY = N3.frac (-10864220963) (57855255773) := rfl
  have hInt2 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10864220963 : Int) * (-10864220963 : Int) * (3347230620559249827529 : Int) = (118031297132888647369 : Int) * 57855255773 * 57855255773 := rfl
  have hBridge6 : (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) = N3.frac (118031297132888647369) (3347230620559249827529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F04LogY ^ 2) = (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) := pow_two q11EdgeS004G020082F04LogY
  have hBridge8 : (q11EdgeS004G020082F04LogY ^ 2) = N3.frac (118031297132888647369) (3347230620559249827529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F04LogH0 = N3.frac (210483405103580365127302727762953537052273948653522459655760311364077436201205496199374380909125564382284021076) (207985652961880204049994430215741839649418477266516546750946202915176870874718047953604518564337206305058581255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F04LogH1 = N3.frac (21161778294175662442077795640968376635376458284847891226975320586672645040741871352241509) (62136636682395759364238986031016351069719463395144557500730911799817989583051473849654095) := rfl
  have hInt19 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62136636682395759364238986031016351069719463395144557500730911799817989583051473849654095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (207985652961880204049994430215741839649418477266516546750946202915176870874718047953604518564337206305058581255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (118031297132888647369 : Int) * (21161778294175662442077795640968376635376458284847891226975320586672645040741871352241509 : Int) * (207985652961880204049994430215741839649418477266516546750946202915176870874718047953604518564337206305058581255 : Int) = (2497752141700161077308297547211697402855471387005912904814108448900565326487448245769862344788358077225439821 : Int) * 3347230620559249827529 * 62136636682395759364238986031016351069719463395144557500730911799817989583051473849654095 := rfl
  have hBridge23 : ((q11EdgeS004G020082F04LogY ^ 2) * q11EdgeS004G020082F04LogH1) = N3.frac (2497752141700161077308297547211697402855471387005912904814108448900565326487448245769862344788358077225439821) (207985652961880204049994430215741839649418477266516546750946202915176870874718047953604518564337206305058581255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (207985652961880204049994430215741839649418477266516546750946202915176870874718047953604518564337206305058581255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (207985652961880204049994430215741839649418477266516546750946202915176870874718047953604518564337206305058581255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 207985652961880204049994430215741839649418477266516546750946202915176870874718047953604518564337206305058581255 + (2497752141700161077308297547211697402855471387005912904814108448900565326487448245769862344788358077225439821 : Int) * 1) * (207985652961880204049994430215741839649418477266516546750946202915176870874718047953604518564337206305058581255 : Int) = (210483405103580365127302727762953537052273948653522459655760311364077436201205496199374380909125564382284021076 : Int) * 1 * 207985652961880204049994430215741839649418477266516546750946202915176870874718047953604518564337206305058581255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082F04LogY ^ 2) * q11EdgeS004G020082F04LogH1)) = N3.frac (210483405103580365127302727762953537052273948653522459655760311364077436201205496199374380909125564382284021076) (207985652961880204049994430215741839649418477266516546750946202915176870874718047953604518564337206305058581255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (207985652961880204049994430215741839649418477266516546750946202915176870874718047953604518564337206305058581255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (207985652961880204049994430215741839649418477266516546750946202915176870874718047953604518564337206305058581255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (210483405103580365127302727762953537052273948653522459655760311364077436201205496199374380909125564382284021076 : Int) * 207985652961880204049994430215741839649418477266516546750946202915176870874718047953604518564337206305058581255 = (210483405103580365127302727762953537052273948653522459655760311364077436201205496199374380909125564382284021076 : Int) * 207985652961880204049994430215741839649418477266516546750946202915176870874718047953604518564337206305058581255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082F04LogY ^ 2) * q11EdgeS004G020082F04LogH1)) = q11EdgeS004G020082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F04LogY ^ 2) 0 5 q11EdgeS004G020082F04LogH1 q11EdgeS004G020082F04LogH0 q11EdgeS004G020082F04LogH1_exact hBridge32
theorem q11EdgeS004G020082F04LogP0_exact : (q11EdgeS004G020082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G020082F04LogP0 := by
  have hBridge1 : q11EdgeS004G020082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G020082F04LogP1_exact : (q11EdgeS004G020082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G020082F04LogP1 := by
  have hBridge1 : q11EdgeS004G020082F04LogP1 = N3.frac (118031297132888647369) (3347230620559249827529) := rfl
  have hBridge2 : q11EdgeS004G020082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082F04LogY = N3.frac (-10864220963) (57855255773) := rfl
  have hInt4 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10864220963 : Int) * (-10864220963 : Int) * (3347230620559249827529 : Int) = (118031297132888647369 : Int) * 57855255773 * 57855255773 := rfl
  have hBridge8 : (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) = N3.frac (118031297132888647369) (3347230620559249827529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F04LogY ^ 2) = (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) := pow_two q11EdgeS004G020082F04LogY
  have hBridge10 : (q11EdgeS004G020082F04LogY ^ 2) = N3.frac (118031297132888647369) (3347230620559249827529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (118031297132888647369 : Int) * (3347230620559249827529 : Int) = (118031297132888647369 : Int) * 1 * 3347230620559249827529 := rfl
  have hBridge15 : (q11EdgeS004G020082F04LogP0 * (q11EdgeS004G020082F04LogY ^ 2)) = N3.frac (118031297132888647369) (3347230620559249827529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (118031297132888647369 : Int) * 3347230620559249827529 = (118031297132888647369 : Int) * 3347230620559249827529 := rfl
  have hBridge19 : (q11EdgeS004G020082F04LogP0 * (q11EdgeS004G020082F04LogY ^ 2)) = q11EdgeS004G020082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F04LogY ^ 2) 0 q11EdgeS004G020082F04LogP0 q11EdgeS004G020082F04LogP1 q11EdgeS004G020082F04LogP0_exact hBridge19
theorem q11EdgeS004G020082F04LogP2_exact : (q11EdgeS004G020082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G020082F04LogP2 := by
  have hBridge1 : q11EdgeS004G020082F04LogP2 = N3.frac (13931387102872247828736807785562430622161) (11203952827209460694182335845551216246245841) := rfl
  have hBridge2 : q11EdgeS004G020082F04LogP1 = N3.frac (118031297132888647369) (3347230620559249827529) := rfl
  have hBridge3 : q11EdgeS004G020082F04LogY = N3.frac (-10864220963) (57855255773) := rfl
  have hInt4 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10864220963 : Int) * (-10864220963 : Int) * (3347230620559249827529 : Int) = (118031297132888647369 : Int) * 57855255773 * 57855255773 := rfl
  have hBridge8 : (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) = N3.frac (118031297132888647369) (3347230620559249827529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F04LogY ^ 2) = (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) := pow_two q11EdgeS004G020082F04LogY
  have hBridge10 : (q11EdgeS004G020082F04LogY ^ 2) = N3.frac (118031297132888647369) (3347230620559249827529) := hBridge9.trans hBridge8
  have hInt11 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11203952827209460694182335845551216246245841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118031297132888647369 : Int) * (118031297132888647369 : Int) * (11203952827209460694182335845551216246245841 : Int) = (13931387102872247828736807785562430622161 : Int) * 3347230620559249827529 * 3347230620559249827529 := rfl
  have hBridge15 : (q11EdgeS004G020082F04LogP1 * (q11EdgeS004G020082F04LogY ^ 2)) = N3.frac (13931387102872247828736807785562430622161) (11203952827209460694182335845551216246245841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11203952827209460694182335845551216246245841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11203952827209460694182335845551216246245841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13931387102872247828736807785562430622161 : Int) * 11203952827209460694182335845551216246245841 = (13931387102872247828736807785562430622161 : Int) * 11203952827209460694182335845551216246245841 := rfl
  have hBridge19 : (q11EdgeS004G020082F04LogP1 * (q11EdgeS004G020082F04LogY ^ 2)) = q11EdgeS004G020082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F04LogY ^ 2) 1 q11EdgeS004G020082F04LogP1 q11EdgeS004G020082F04LogP2 q11EdgeS004G020082F04LogP1_exact hBridge19
theorem q11EdgeS004G020082F04LogP3_exact : (q11EdgeS004G020082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G020082F04LogP3 := by
  have hBridge1 : q11EdgeS004G020082F04LogP3 = N3.frac (1644339690612407024605863963339013115332519385099880405744409) (37502213974536884675513513236931197732978411110500589372983556889) := rfl
  have hBridge2 : q11EdgeS004G020082F04LogP2 = N3.frac (13931387102872247828736807785562430622161) (11203952827209460694182335845551216246245841) := rfl
  have hBridge3 : q11EdgeS004G020082F04LogY = N3.frac (-10864220963) (57855255773) := rfl
  have hInt4 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10864220963 : Int) * (-10864220963 : Int) * (3347230620559249827529 : Int) = (118031297132888647369 : Int) * 57855255773 * 57855255773 := rfl
  have hBridge8 : (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) = N3.frac (118031297132888647369) (3347230620559249827529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F04LogY ^ 2) = (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) := pow_two q11EdgeS004G020082F04LogY
  have hBridge10 : (q11EdgeS004G020082F04LogY ^ 2) = N3.frac (118031297132888647369) (3347230620559249827529) := hBridge9.trans hBridge8
  have hInt11 : (11203952827209460694182335845551216246245841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37502213974536884675513513236931197732978411110500589372983556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13931387102872247828736807785562430622161 : Int) * (118031297132888647369 : Int) * (37502213974536884675513513236931197732978411110500589372983556889 : Int) = (1644339690612407024605863963339013115332519385099880405744409 : Int) * 11203952827209460694182335845551216246245841 * 3347230620559249827529 := rfl
  have hBridge15 : (q11EdgeS004G020082F04LogP2 * (q11EdgeS004G020082F04LogY ^ 2)) = N3.frac (1644339690612407024605863963339013115332519385099880405744409) (37502213974536884675513513236931197732978411110500589372983556889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37502213974536884675513513236931197732978411110500589372983556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37502213974536884675513513236931197732978411110500589372983556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1644339690612407024605863963339013115332519385099880405744409 : Int) * 37502213974536884675513513236931197732978411110500589372983556889 = (1644339690612407024605863963339013115332519385099880405744409 : Int) * 37502213974536884675513513236931197732978411110500589372983556889 := rfl
  have hBridge19 : (q11EdgeS004G020082F04LogP2 * (q11EdgeS004G020082F04LogY ^ 2)) = q11EdgeS004G020082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F04LogY ^ 2) 2 q11EdgeS004G020082F04LogP2 q11EdgeS004G020082F04LogP3 q11EdgeS004G020082F04LogP2_exact hBridge19
theorem q11EdgeS004G020082F04LogP4_exact : (q11EdgeS004G020082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G020082F04LogP4 := by
  have hBridge1 : q11EdgeS004G020082F04LogP4 = N3.frac (194083546610075202706783754147611331136450706984870654579793564851514409544309921) (125528558954334867402503002082861315292362552313423348486325074343066645622326209797281) := rfl
  have hBridge2 : q11EdgeS004G020082F04LogP3 = N3.frac (1644339690612407024605863963339013115332519385099880405744409) (37502213974536884675513513236931197732978411110500589372983556889) := rfl
  have hBridge3 : q11EdgeS004G020082F04LogY = N3.frac (-10864220963) (57855255773) := rfl
  have hInt4 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10864220963 : Int) * (-10864220963 : Int) * (3347230620559249827529 : Int) = (118031297132888647369 : Int) * 57855255773 * 57855255773 := rfl
  have hBridge8 : (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) = N3.frac (118031297132888647369) (3347230620559249827529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F04LogY ^ 2) = (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) := pow_two q11EdgeS004G020082F04LogY
  have hBridge10 : (q11EdgeS004G020082F04LogY ^ 2) = N3.frac (118031297132888647369) (3347230620559249827529) := hBridge9.trans hBridge8
  have hInt11 : (37502213974536884675513513236931197732978411110500589372983556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (125528558954334867402503002082861315292362552313423348486325074343066645622326209797281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1644339690612407024605863963339013115332519385099880405744409 : Int) * (118031297132888647369 : Int) * (125528558954334867402503002082861315292362552313423348486325074343066645622326209797281 : Int) = (194083546610075202706783754147611331136450706984870654579793564851514409544309921 : Int) * 37502213974536884675513513236931197732978411110500589372983556889 * 3347230620559249827529 := rfl
  have hBridge15 : (q11EdgeS004G020082F04LogP3 * (q11EdgeS004G020082F04LogY ^ 2)) = N3.frac (194083546610075202706783754147611331136450706984870654579793564851514409544309921) (125528558954334867402503002082861315292362552313423348486325074343066645622326209797281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (125528558954334867402503002082861315292362552313423348486325074343066645622326209797281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (125528558954334867402503002082861315292362552313423348486325074343066645622326209797281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (194083546610075202706783754147611331136450706984870654579793564851514409544309921 : Int) * 125528558954334867402503002082861315292362552313423348486325074343066645622326209797281 = (194083546610075202706783754147611331136450706984870654579793564851514409544309921 : Int) * 125528558954334867402503002082861315292362552313423348486325074343066645622326209797281 := rfl
  have hBridge19 : (q11EdgeS004G020082F04LogP3 * (q11EdgeS004G020082F04LogY ^ 2)) = q11EdgeS004G020082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F04LogY ^ 2) 3 q11EdgeS004G020082F04LogP3 q11EdgeS004G020082F04LogP4 q11EdgeS004G020082F04LogP3_exact hBridge19
theorem q11EdgeS004G020082F04LogP5_exact : (q11EdgeS004G020082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G020082F04LogP5 := by
  have hBridge1 : q11EdgeS004G020082F04LogP5 = N3.frac (22907932758538629428610756155644675474991674279051730760055246086208250085072410161153586072217247849) (420173036286626674848473596395438059897815105588922316668578187707428021969127369603241451645125669303148649) := rfl
  have hBridge2 : q11EdgeS004G020082F04LogP4 = N3.frac (194083546610075202706783754147611331136450706984870654579793564851514409544309921) (125528558954334867402503002082861315292362552313423348486325074343066645622326209797281) := rfl
  have hBridge3 : q11EdgeS004G020082F04LogY = N3.frac (-10864220963) (57855255773) := rfl
  have hInt4 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10864220963 : Int) * (-10864220963 : Int) * (3347230620559249827529 : Int) = (118031297132888647369 : Int) * 57855255773 * 57855255773 := rfl
  have hBridge8 : (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) = N3.frac (118031297132888647369) (3347230620559249827529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F04LogY ^ 2) = (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) := pow_two q11EdgeS004G020082F04LogY
  have hBridge10 : (q11EdgeS004G020082F04LogY ^ 2) = N3.frac (118031297132888647369) (3347230620559249827529) := hBridge9.trans hBridge8
  have hInt11 : (125528558954334867402503002082861315292362552313423348486325074343066645622326209797281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (420173036286626674848473596395438059897815105588922316668578187707428021969127369603241451645125669303148649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194083546610075202706783754147611331136450706984870654579793564851514409544309921 : Int) * (118031297132888647369 : Int) * (420173036286626674848473596395438059897815105588922316668578187707428021969127369603241451645125669303148649 : Int) = (22907932758538629428610756155644675474991674279051730760055246086208250085072410161153586072217247849 : Int) * 125528558954334867402503002082861315292362552313423348486325074343066645622326209797281 * 3347230620559249827529 := rfl
  have hBridge15 : (q11EdgeS004G020082F04LogP4 * (q11EdgeS004G020082F04LogY ^ 2)) = N3.frac (22907932758538629428610756155644675474991674279051730760055246086208250085072410161153586072217247849) (420173036286626674848473596395438059897815105588922316668578187707428021969127369603241451645125669303148649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (420173036286626674848473596395438059897815105588922316668578187707428021969127369603241451645125669303148649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (420173036286626674848473596395438059897815105588922316668578187707428021969127369603241451645125669303148649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22907932758538629428610756155644675474991674279051730760055246086208250085072410161153586072217247849 : Int) * 420173036286626674848473596395438059897815105588922316668578187707428021969127369603241451645125669303148649 = (22907932758538629428610756155644675474991674279051730760055246086208250085072410161153586072217247849 : Int) * 420173036286626674848473596395438059897815105588922316668578187707428021969127369603241451645125669303148649 := rfl
  have hBridge19 : (q11EdgeS004G020082F04LogP4 * (q11EdgeS004G020082F04LogY ^ 2)) = q11EdgeS004G020082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F04LogY ^ 2) 4 q11EdgeS004G020082F04LogP4 q11EdgeS004G020082F04LogP5 q11EdgeS004G020082F04LogP4_exact hBridge19
theorem q11EdgeS004G020082F04LogP6_exact : (q11EdgeS004G020082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G020082F04LogP6 := by
  have hBridge1 : q11EdgeS004G020082F04LogP6 = N3.frac (2703853018123306454363499807104695651785269737416626893183929239891445517750102430090688545041408791188597770365434759281) (1406416052991949600637226908634551523396419883606029380318937031328292149910126335414443142613060233031373344215748951569899358321) := rfl
  have hBridge2 : q11EdgeS004G020082F04LogP5 = N3.frac (22907932758538629428610756155644675474991674279051730760055246086208250085072410161153586072217247849) (420173036286626674848473596395438059897815105588922316668578187707428021969127369603241451645125669303148649) := rfl
  have hBridge3 : q11EdgeS004G020082F04LogY = N3.frac (-10864220963) (57855255773) := rfl
  have hInt4 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10864220963 : Int) * (-10864220963 : Int) * (3347230620559249827529 : Int) = (118031297132888647369 : Int) * 57855255773 * 57855255773 := rfl
  have hBridge8 : (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) = N3.frac (118031297132888647369) (3347230620559249827529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F04LogY ^ 2) = (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) := pow_two q11EdgeS004G020082F04LogY
  have hBridge10 : (q11EdgeS004G020082F04LogY ^ 2) = N3.frac (118031297132888647369) (3347230620559249827529) := hBridge9.trans hBridge8
  have hInt11 : (420173036286626674848473596395438059897815105588922316668578187707428021969127369603241451645125669303148649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1406416052991949600637226908634551523396419883606029380318937031328292149910126335414443142613060233031373344215748951569899358321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22907932758538629428610756155644675474991674279051730760055246086208250085072410161153586072217247849 : Int) * (118031297132888647369 : Int) * (1406416052991949600637226908634551523396419883606029380318937031328292149910126335414443142613060233031373344215748951569899358321 : Int) = (2703853018123306454363499807104695651785269737416626893183929239891445517750102430090688545041408791188597770365434759281 : Int) * 420173036286626674848473596395438059897815105588922316668578187707428021969127369603241451645125669303148649 * 3347230620559249827529 := rfl
  have hBridge15 : (q11EdgeS004G020082F04LogP5 * (q11EdgeS004G020082F04LogY ^ 2)) = N3.frac (2703853018123306454363499807104695651785269737416626893183929239891445517750102430090688545041408791188597770365434759281) (1406416052991949600637226908634551523396419883606029380318937031328292149910126335414443142613060233031373344215748951569899358321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1406416052991949600637226908634551523396419883606029380318937031328292149910126335414443142613060233031373344215748951569899358321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1406416052991949600637226908634551523396419883606029380318937031328292149910126335414443142613060233031373344215748951569899358321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2703853018123306454363499807104695651785269737416626893183929239891445517750102430090688545041408791188597770365434759281 : Int) * 1406416052991949600637226908634551523396419883606029380318937031328292149910126335414443142613060233031373344215748951569899358321 = (2703853018123306454363499807104695651785269737416626893183929239891445517750102430090688545041408791188597770365434759281 : Int) * 1406416052991949600637226908634551523396419883606029380318937031328292149910126335414443142613060233031373344215748951569899358321 := rfl
  have hBridge19 : (q11EdgeS004G020082F04LogP5 * (q11EdgeS004G020082F04LogY ^ 2)) = q11EdgeS004G020082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F04LogY ^ 2) 5 q11EdgeS004G020082F04LogP5 q11EdgeS004G020082F04LogP6 q11EdgeS004G020082F04LogP5_exact hBridge19
def q11EdgeS004G020082F04LogPositive : QI := ⟨((2077421257585 : Rat) / 549755813888), ((4154842516819 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G020082F04LogPositive_exact : logPos q11EdgeS004G020082F04LogArgument q11EdgeS004G020082F04LogK = q11EdgeS004G020082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G020082F04LogArgument q11EdgeS004G020082F04LogK q11EdgeS004G020082F04LogDown q11EdgeS004G020082F04LogUp q11EdgeS004G020082F04LogY q11EdgeS004G020082F04LogH0 q11EdgeS004G020082F04LogP6 q11EdgeS004G020082F04LogPositive
    q11EdgeS004G020082F04LogDown_exact q11EdgeS004G020082F04LogUp_exact q11EdgeS004G020082F04LogY_exact q11EdgeS004G020082F04LogH0_exact q11EdgeS004G020082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F04LogDown = N3.frac (23495517405) (34359738368) := rfl
  have hBridge5 : q11EdgeS004G020082F04LogUp = N3.frac (751856556961) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G020082F04LogY = N3.frac (-10864220963) (57855255773) := rfl
  have hBridge7 : q11EdgeS004G020082F04LogH0 = N3.frac (210483405103580365127302727762953537052273948653522459655760311364077436201205496199374380909125564382284021076) (207985652961880204049994430215741839649418477266516546750946202915176870874718047953604518564337206305058581255) := rfl
  have hBridge8 : q11EdgeS004G020082F04LogP6 = N3.frac (2703853018123306454363499807104695651785269737416626893183929239891445517750102430090688545041408791188597770365434759281) (1406416052991949600637226908634551523396419883606029380318937031328292149910126335414443142613060233031373344215748951569899358321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (23495517405 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23495517404 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G020082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (57855255773 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57855255772 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-10864220963 : Int) * 1 < (0 : Int) * 57855255773 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10864220962 rfl
  have hBridge16 : q11EdgeS004G020082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G020082F04LogY) = N3.frac (10864220963) (57855255773) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-10864220963) (57855255773))
  have hInt18 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (207985652961880204049994430215741839649418477266516546750946202915176870874718047953604518564337206305058581255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12033063149223994224297858239357143703854658652966500701012704699420716087990606903615068658828255826999432482256528335115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-10864220963 : Int) * (210483405103580365127302727762953537052273948653522459655760311364077436201205496199374380909125564382284021076 : Int) * (12033063149223994224297858239357143703854658652966500701012704699420716087990606903615068658828255826999432482256528335115 : Int) = (-2286738222089938989171236458609361912038311859780384329983432938425017207532431837680059976558068954561216207593813016188 : Int) * 57855255773 * 207985652961880204049994430215741839649418477266516546750946202915176870874718047953604518564337206305058581255 := rfl
  have hBridge22 : (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogH0) = N3.frac (-2286738222089938989171236458609361912038311859780384329983432938425017207532431837680059976558068954561216207593813016188) (12033063149223994224297858239357143703854658652966500701012704699420716087990606903615068658828255826999432482256528335115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12033063149223994224297858239357143703854658652966500701012704699420716087990606903615068658828255826999432482256528335115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12033063149223994224297858239357143703854658652966500701012704699420716087990606903615068658828255826999432482256528335115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2286738222089938989171236458609361912038311859780384329983432938425017207532431837680059976558068954561216207593813016188 : Int) * (12033063149223994224297858239357143703854658652966500701012704699420716087990606903615068658828255826999432482256528335115 : Int) = (-4573476444179877978342472917218723824076623719560768659966865876850034415064863675360119953116137909122432415187626032376 : Int) * 1 * 12033063149223994224297858239357143703854658652966500701012704699420716087990606903615068658828255826999432482256528335115 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogH0)) = N3.frac (-4573476444179877978342472917218723824076623719560768659966865876850034415064863675360119953116137909122432415187626032376) (12033063149223994224297858239357143703854658652966500701012704699420716087990606903615068658828255826999432482256528335115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1406416052991949600637226908634551523396419883606029380318937031328292149910126335414443142613060233031373344215748951569899358321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81368560469102366054791966584490080571246666038529719363304794262979656264318418098145795974244515352285087963056525687833117263530030837133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10864220963 : Int) * (2703853018123306454363499807104695651785269737416626893183929239891445517750102430090688545041408791188597770365434759281 : Int) * (81368560469102366054791966584490080571246666038529719363304794262979656264318418098145795974244515352285087963056525687833117263530030837133 : Int) = (29375256640366044900369137426393290835860475855851223357678405862737298238313051416388500482142843092283653583379216482389499007603 : Int) * 57855255773 * 1406416052991949600637226908634551523396419883606029380318937031328292149910126335414443142613060233031373344215748951569899358321 := rfl
  have hBridge32 : ((-q11EdgeS004G020082F04LogY) * q11EdgeS004G020082F04LogP6) = N3.frac (29375256640366044900369137426393290835860475855851223357678405862737298238313051416388500482142843092283653583379216482389499007603) (81368560469102366054791966584490080571246666038529719363304794262979656264318418098145795974244515352285087963056525687833117263530030837133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (57855255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-10864220963 : Int) * (-10864220963 : Int) * (3347230620559249827529 : Int) = (118031297132888647369 : Int) * 57855255773 * 57855255773 := rfl
  have hBridge37 : (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) = N3.frac (118031297132888647369) (3347230620559249827529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G020082F04LogY ^ 2) = (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogY) := pow_two q11EdgeS004G020082F04LogY
  have hBridge39 : (q11EdgeS004G020082F04LogY ^ 2) = N3.frac (118031297132888647369) (3347230620559249827529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3347230620559249827529 - (118031297132888647369 : Int) * 1) * (3347230620559249827529 : Int) = (3229199323426361180160 : Int) * 1 * 3347230620559249827529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G020082F04LogY ^ 2)) = N3.frac (3229199323426361180160) (3347230620559249827529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (81368560469102366054791966584490080571246666038529719363304794262979656264318418098145795974244515352285087963056525687833117263530030837133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3347230620559249827529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (78499311879233941676164651197055997959583571236076165272286877886055634275379941056850261672942799461726901111597708357310720824180022968320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3229199323426361180160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (29375256640366044900369137426393290835860475855851223357678405862737298238313051416388500482142843092283653583379216482389499007603 : Int) * 3347230620559249827529 * (78499311879233941676164651197055997959583571236076165272286877886055634275379941056850261672942799461726901111597708357310720824180022968320 : Int) = (29375256640366044900369137426393290835860475855851223357678405862737298238313051416388500482142843092283653583379216482389499007603 : Int) * 81368560469102366054791966584490080571246666038529719363304794262979656264318418098145795974244515352285087963056525687833117263530030837133 * (3229199323426361180160 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G020082F04LogY) * q11EdgeS004G020082F04LogP6) / ((1 : Rat) - (q11EdgeS004G020082F04LogY ^ 2))) = N3.frac (29375256640366044900369137426393290835860475855851223357678405862737298238313051416388500482142843092283653583379216482389499007603) (78499311879233941676164651197055997959583571236076165272286877886055634275379941056850261672942799461726901111597708357310720824180022968320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (78499311879233941676164651197055997959583571236076165272286877886055634275379941056850261672942799461726901111597708357310720824180022968320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (39249655939616970838082325598527998979791785618038082636143438943027817137689970528425130836471399730863450555798854178655360412090011484160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (29375256640366044900369137426393290835860475855851223357678405862737298238313051416388500482142843092283653583379216482389499007603 : Int) * (39249655939616970838082325598527998979791785618038082636143438943027817137689970528425130836471399730863450555798854178655360412090011484160 : Int) = (29375256640366044900369137426393290835860475855851223357678405862737298238313051416388500482142843092283653583379216482389499007603 : Int) * 1 * 78499311879233941676164651197055997959583571236076165272286877886055634275379941056850261672942799461726901111597708357310720824180022968320 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G020082F04LogY) * q11EdgeS004G020082F04LogP6) / ((1 : Rat) - (q11EdgeS004G020082F04LogY ^ 2)))) = N3.frac (29375256640366044900369137426393290835860475855851223357678405862737298238313051416388500482142843092283653583379216482389499007603) (39249655939616970838082325598527998979791785618038082636143438943027817137689970528425130836471399730863450555798854178655360412090011484160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G020082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G020082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G020082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G020082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((751856556961 : Int) * 34359738368 - (23495517405 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS004G020082F04LogUp - q11EdgeS004G020082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (751856556960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (23495517405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (751856556960 : Int) = (1 : Int) * 1099511627776 * (23495517405 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G020082F04LogUp - q11EdgeS004G020082F04LogDown) / q11EdgeS004G020082F04LogDown) = N3.frac (1) (751856556960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (12033063149223994224297858239357143703854658652966500701012704699420716087990606903615068658828255826999432482256528335115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (39249655939616970838082325598527998979791785618038082636143438943027817137689970528425130836471399730863450555798854178655360412090011484160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (143915405111928893072968527194602662925903213932806302999192609457768662838196558604225479733728465679832652037929131988402988177663375441920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4573476444179877978342472917218723824076623719560768659966865876850034415064863675360119953116137909122432415187626032376 : Int) * 39249655939616970838082325598527998979791785618038082636143438943027817137689970528425130836471399730863450555798854178655360412090011484160 - (29375256640366044900369137426393290835860475855851223357678405862737298238313051416388500482142843092283653583379216482389499007603 : Int) * 12033063149223994224297858239357143703854658652966500701012704699420716087990606903615068658828255826999432482256528335115) * (143915405111928893072968527194602662925903213932806302999192609457768662838196558604225479733728465679832652037929131988402988177663375441920 : Int) = (-54698766919753948688974073318388428671851020064132091195398184513917662931534436792717713317044798555718405070639663199038573859282124986619 : Int) * 12033063149223994224297858239357143703854658652966500701012704699420716087990606903615068658828255826999432482256528335115 * 39249655939616970838082325598527998979791785618038082636143438943027817137689970528425130836471399730863450555798854178655360412090011484160 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082F04LogY) * q11EdgeS004G020082F04LogP6) / ((1 : Rat) - (q11EdgeS004G020082F04LogY ^ 2))))) = N3.frac (-54698766919753948688974073318388428671851020064132091195398184513917662931534436792717713317044798555718405070639663199038573859282124986619) (143915405111928893072968527194602662925903213932806302999192609457768662838196558604225479733728465679832652037929131988402988177663375441920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G020082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (143915405111928893072968527194602662925903213932806302999192609457768662838196558604225479733728465679832652037929131988402988177663375441920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (13724842559044732386872151107273355763044663804321890163344632097031465801067024097845600102780195777877106860917008589592264955297792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-54698766919753948688974073318388428671851020064132091195398184513917662931534436792717713317044798555718405070639663199038573859282124986619 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 143915405111928893072968527194602662925903213932806302999192609457768662838196558604225479733728465679832652037929131988402988177663375441920) * (13724842559044732386872151107273355763044663804321890163344632097031465801067024097845600102780195777877106860917008589592264955297792000000000000000000000 : Int) = (51863534625539890970893431196254584599088530775560233810815528612242600281193303636995885785664280131657161678157680480915537880061090764946392163559646709 : Int) * 143915405111928893072968527194602662925903213932806302999192609457768662838196558604225479733728465679832652037929131988402988177663375441920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082F04LogY) * q11EdgeS004G020082F04LogP6) / ((1 : Rat) - (q11EdgeS004G020082F04LogY ^ 2))))) + ((q11EdgeS004G020082F04LogK : Rat) * L2.lo)) = N3.frac (51863534625539890970893431196254584599088530775560233810815528612242600281193303636995885785664280131657161678157680480915537880061090764946392163559646709) (13724842559044732386872151107273355763044663804321890163344632097031465801067024097845600102780195777877106860917008589592264955297792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (12033063149223994224297858239357143703854658652966500701012704699420716087990606903615068658828255826999432482256528335115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (39249655939616970838082325598527998979791785618038082636143438943027817137689970528425130836471399730863450555798854178655360412090011484160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (431746215335786679218905581583807988777709641798418908997577828373305988514589675812676439201185397039497956113787395965208964532990126325760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4573476444179877978342472917218723824076623719560768659966865876850034415064863675360119953116137909122432415187626032376 : Int) * 39249655939616970838082325598527998979791785618038082636143438943027817137689970528425130836471399730863450555798854178655360412090011484160 + (29375256640366044900369137426393290835860475855851223357678405862737298238313051416388500482142843092283653583379216482389499007603 : Int) * 12033063149223994224297858239357143703854658652966500701012704699420716087990606903615068658828255826999432482256528335115) * (431746215335786679218905581583807988777709641798418908997577828373305988514589675812676439201185397039497956113787395965208964532990126325760 : Int) = (-164096300113006199978869232147044262634900661803465804757467639672828059814382749135266008790587385060012667181678610762772958965277396792591 : Int) * 12033063149223994224297858239357143703854658652966500701012704699420716087990606903615068658828255826999432482256528335115 * 39249655939616970838082325598527998979791785618038082636143438943027817137689970528425130836471399730863450555798854178655360412090011484160 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F04LogY) * q11EdgeS004G020082F04LogP6) / ((1 : Rat) - (q11EdgeS004G020082F04LogY ^ 2))))) = N3.frac (-164096300113006199978869232147044262634900661803465804757467639672828059814382749135266008790587385060012667181678610762772958965277396792591) (431746215335786679218905581583807988777709641798418908997577828373305988514589675812676439201185397039497956113787395965208964532990126325760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (431746215335786679218905581583807988777709641798418908997577828373305988514589675812676439201185397039497956113787395965208964532990126325760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (751856556960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (86349243067157335843781116316761597755541928359683781799515565674661197702917935162535287840237079407899591222757479193041792906598025265152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-164096300113006199978869232147044262634900661803465804757467639672828059814382749135266008790587385060012667181678610762772958965277396792591 : Int) * 751856556960 + (1 : Int) * 431746215335786679218905581583807988777709641798418908997577828373305988514589675812676439201185397039497956113787395965208964532990126325760) * (86349243067157335843781116316761597755541928359683781799515565674661197702917935162535287840237079407899591222757479193041792906598025265152 : Int) = (-32819260022486391967559135711693625438755947755644209689156340081466921650066510969846933502548102469641506901985313271839365371984776573187 : Int) * 431746215335786679218905581583807988777709641798418908997577828373305988514589675812676439201185397039497956113787395965208964532990126325760 * 751856556960 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F04LogY) * q11EdgeS004G020082F04LogP6) / ((1 : Rat) - (q11EdgeS004G020082F04LogY ^ 2))))) + ((q11EdgeS004G020082F04LogUp - q11EdgeS004G020082F04LogDown) / q11EdgeS004G020082F04LogDown)) = N3.frac (-32819260022486391967559135711693625438755947755644209689156340081466921650066510969846933502548102469641506901985313271839365371984776573187) (86349243067157335843781116316761597755541928359683781799515565674661197702917935162535287840237079407899591222757479193041792906598025265152) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G020082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (86349243067157335843781116316761597755541928359683781799515565674661197702917935162535287840237079407899591222757479193041792906598025265152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (41174527677134197160616453321820067289133991412965670490033896291094397403201072293536800308340587333631320582751025768776794865893376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-32819260022486391967559135711693625438755947755644209689156340081466921650066510969846933502548102469641506901985313271839365371984776573187 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 86349243067157335843781116316761597755541928359683781799515565674661197702917935162535287840237079407899591222757479193041792906598025265152) * (41174527677134197160616453321820067289133991412965670490033896291094397403201072293536800308340587333631320582751025768776794865893376000000000000000000000 : Int) = (155590603938306177870996812247278909484319916944417334072625181473592357537444373048129677427019373652820581269481236902127324476079308106236085611925081633 : Int) * 86349243067157335843781116316761597755541928359683781799515565674661197702917935162535287840237079407899591222757479193041792906598025265152 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F04LogY) * q11EdgeS004G020082F04LogP6) / ((1 : Rat) - (q11EdgeS004G020082F04LogY ^ 2))))) + ((q11EdgeS004G020082F04LogUp - q11EdgeS004G020082F04LogDown) / q11EdgeS004G020082F04LogDown)) + ((q11EdgeS004G020082F04LogK : Rat) * L2.hi)) = N3.frac (155590603938306177870996812247278909484319916944417334072625181473592357537444373048129677427019373652820581269481236902127324476079308106236085611925081633) (41174527677134197160616453321820067289133991412965670490033896291094397403201072293536800308340587333631320582751025768776794865893376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (13724842559044732386872151107273355763044663804321890163344632097031465801067024097845600102780195777877106860917008589592264955297792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4154842515170 : Int) * 13724842559044732386872151107273355763044663804321890163344632097031465801067024097845600102780195777877106860917008589592264955297792000000000000000000000 ≤ (51863534625539890970893431196254584599088530775560233810815528612242600281193303636995885785664280131657161678157680480915537880061090764946392163559646709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10629001417155775847807287791825341172681553105640136956236897448611329184554085457434157597688111943871749353925145630032431660784009133917583480071389184 rfl
  have hInt115 : (51863534625539890970893431196254584599088530775560233810815528612242600281193303636995885785664280131657161678157680480915537880061090764946392163559646709 : Int) * 1099511627776 < ((4154842515170 : Int)+1) * 13724842559044732386872151107273355763044663804321890163344632097031465801067024097845600102780195777877106860917008589592264955297792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3095841141888956539064863315448014590363110698681753207107734648420136616512938640411442505092083834005357506991862959559833294513782866082416519928610815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082F04LogY) * q11EdgeS004G020082F04LogP6) / ((1 : Rat) - (q11EdgeS004G020082F04LogY ^ 2))))) + ((q11EdgeS004G020082F04LogK : Rat) * L2.lo))) = N3.frac (4154842515170) 1099511627776 := root129_rdn_cert (4154842515170 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (41174527677134197160616453321820067289133991412965670490033896291094397403201072293536800308340587333631320582751025768776794865893376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4154842516819 : Int)-1) * 41174527677134197160616453321820067289133991412965670490033896291094397403201072293536800308340587333631320582751025768776794865893376000000000000000000000 < (155590603938306177870996812247278909484319916944417334072625181473592357537444373048129677427019373652820581269481236902127324476079308106236085611925081633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1294870865200865700981501655169242013140725817195631335489727933818743406037352307390654495636539931532953932142430017951302484672859718239543261510238207 rfl
  have hInt119 : (155590603938306177870996812247278909484319916944417334072625181473592357537444373048129677427019373652820581269481236902127324476079308106236085611925081633 : Int) * 1099511627776 ≤ (4154842516819 : Int) * 41174527677134197160616453321820067289133991412965670490033896291094397403201072293536800308340587333631320582751025768776794865893376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39879656811933331459634951666650825275993265595770039154544168357275653997163719986146145812704047402098366650608595750825492381220516281760456738489761792 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F04LogY) * q11EdgeS004G020082F04LogP6) / ((1 : Rat) - (q11EdgeS004G020082F04LogY ^ 2))))) + ((q11EdgeS004G020082F04LogUp - q11EdgeS004G020082F04LogDown) / q11EdgeS004G020082F04LogDown)) + ((q11EdgeS004G020082F04LogK : Rat) * L2.hi))) = N3.frac (4154842516819) 1099511627776 := root129_rup_cert (4154842516819 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G020082F04LogPositive.lo = N3.frac (2077421257585) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G020082F04LogPositive.hi = N3.frac (4154842516819) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4154842515170 : Int) * 549755813888 = (2077421257585 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082F04LogY) * q11EdgeS004G020082F04LogP6) / ((1 : Rat) - (q11EdgeS004G020082F04LogY ^ 2))))) + ((q11EdgeS004G020082F04LogK : Rat) * L2.lo))) = q11EdgeS004G020082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4154842516819 : Int) * 1099511627776 = (4154842516819 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G020082F04LogY * q11EdgeS004G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F04LogY) * q11EdgeS004G020082F04LogP6) / ((1 : Rat) - (q11EdgeS004G020082F04LogY ^ 2))))) + ((q11EdgeS004G020082F04LogUp - q11EdgeS004G020082F04LogDown) / q11EdgeS004G020082F04LogDown)) + ((q11EdgeS004G020082F04LogK : Rat) * L2.hi))) = q11EdgeS004G020082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G020082F04LogValue : QI := ⟨((2077421257585 : Rat) / 549755813888), ((4154842516819 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G020082F04LogValue_exact : logI q11EdgeS004G020082F04LogArgument = q11EdgeS004G020082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G020082F04LogArgument q11EdgeS004G020082F04LogK q11EdgeS004G020082F04LogPositive q11EdgeS004G020082F04LogValue q11EdgeS004G020082F04LogK_exact q11EdgeS004G020082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F04LogArgument = N3.frac (1450798946982270758568262338671131068949712521) (33150653393527298359355878426495338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33150653393527298359355878426495338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33150653393527298359355878426495338024999999 rfl
  have hInt7 : (0 : Int) * 33150653393527298359355878426495338025000000 < (1450798946982270758568262338671131068949712521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1450798946982270758568262338671131068949712520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G020082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082F04LogPositive.lo = N3.frac (2077421257585) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G020082F04LogPositive.hi = N3.frac (4154842516819) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G020082F04LogValue.lo = N3.frac (2077421257585) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G020082F04LogValue.hi = N3.frac (4154842516819) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2077421257585 : Int) * 549755813888 = (2077421257585 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G020082F04LogPositive.lo = q11EdgeS004G020082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4154842516819 : Int) * 1099511627776 = (4154842516819 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G020082F04LogPositive.hi = q11EdgeS004G020082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G020082F04AtanMagnitude : Rat := ((37827671250151032905789 : Rat) / 4457155457550000000000)
def q11EdgeS004G020082F04AtanReduced : Rat := ((4457155457550000000000 : Rat) / 37827671250151032905789)
def q11EdgeS004G020082F04AtanRatio : Rat := ((4457155457550000000000 : Rat) / 37827671250151032905789)
def q11EdgeS004G020082F04AtanDown : Rat := ((129553157527 : Rat) / 1099511627776)
def q11EdgeS004G020082F04AtanUp : Rat := ((16194144691 : Rat) / 137438953472)
def q11EdgeS004G020082F04AtanIndex : Nat := 0
theorem q11EdgeS004G020082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G020082F04AtanArgument = q11EdgeS004G020082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G020082F04AtanArgument = N3.frac (37827671250151032905789) (4457155457550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt5 : (0 : Int) * 4457155457550000000000 ≤ (37827671250151032905789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37827671250151032905789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G020082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G020082F04AtanMagnitude = N3.frac (37827671250151032905789) (4457155457550000000000) := rfl
  have hInt8 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (37827671250151032905789 : Int) * 4457155457550000000000 = (37827671250151032905789 : Int) * 4457155457550000000000 := rfl
  have hBridge11 : q11EdgeS004G020082F04AtanArgument = q11EdgeS004G020082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G020082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G020082F04AtanMagnitude = q11EdgeS004G020082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G020082F04AtanMagnitude = N3.frac (37827671250151032905789) (4457155457550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt5 : (1 : Int) * 4457155457550000000000 < (37827671250151032905789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33370515792601032905788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G020082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37827671250151032905789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (37827671250151032905789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4457155457550000000000 * (37827671250151032905789 : Int) = (4457155457550000000000 : Int) * 1 * (37827671250151032905789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G020082F04AtanMagnitude) = N3.frac (4457155457550000000000) (37827671250151032905789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G020082F04AtanReduced = N3.frac (4457155457550000000000) (37827671250151032905789) := rfl
  have hInt14 : (37827671250151032905789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (37827671250151032905789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4457155457550000000000 : Int) * 37827671250151032905789 = (4457155457550000000000 : Int) * 37827671250151032905789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G020082F04AtanMagnitude) = q11EdgeS004G020082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G020082F04AtanIndex_exact : atIdx q11EdgeS004G020082F04AtanReduced = q11EdgeS004G020082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G020082F04AtanReduced = N3.frac (4457155457550000000000) (37827671250151032905789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (37827671250151032905789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37827671250151032905788 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4457155457550000000000 : Int) * 8 < (1 : Int) * 37827671250151032905789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2170427589751032905788 rfl
  have hBridge13 : q11EdgeS004G020082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G020082F04AtanIndex]
theorem q11EdgeS004G020082F04AtanRatio_exact : (q11EdgeS004G020082F04AtanReduced - (q11EdgeS004G020082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G020082F04AtanReduced * ((q11EdgeS004G020082F04AtanIndex : Rat) / 4)) = q11EdgeS004G020082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G020082F04AtanReduced = N3.frac (4457155457550000000000) (37827671250151032905789) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G020082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G020082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G020082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G020082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (37827671250151032905789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37827671250151032905789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4457155457550000000000 : Int) * 1 - (0 : Int) * 37827671250151032905789) * (37827671250151032905789 : Int) = (4457155457550000000000 : Int) * 37827671250151032905789 * 1 := rfl
  have hBridge16 : (q11EdgeS004G020082F04AtanReduced - ((q11EdgeS004G020082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (4457155457550000000000) (37827671250151032905789) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (37827671250151032905789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4457155457550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 37827671250151032905789 * 1 := rfl
  have hBridge22 : (q11EdgeS004G020082F04AtanReduced * ((q11EdgeS004G020082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G020082F04AtanReduced * ((q11EdgeS004G020082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37827671250151032905789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37827671250151032905789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4457155457550000000000 : Int) * 1 * (37827671250151032905789 : Int) = (4457155457550000000000 : Int) * 37827671250151032905789 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082F04AtanReduced - ((q11EdgeS004G020082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082F04AtanReduced * ((q11EdgeS004G020082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4457155457550000000000) (37827671250151032905789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G020082F04AtanRatio = N3.frac (4457155457550000000000) (37827671250151032905789) := rfl
  have hInt35 : (37827671250151032905789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (37827671250151032905789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4457155457550000000000 : Int) * 37827671250151032905789 = (4457155457550000000000 : Int) * 37827671250151032905789 := rfl
  have hBridge38 : ((q11EdgeS004G020082F04AtanReduced - ((q11EdgeS004G020082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082F04AtanReduced * ((q11EdgeS004G020082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G020082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G020082F04AtanDown_exact : rdn q11EdgeS004G020082F04AtanRatio = q11EdgeS004G020082F04AtanDown := by
  have hBridge1 : q11EdgeS004G020082F04AtanRatio = N3.frac (4457155457550000000000) (37827671250151032905789) := rfl
  have hInt2 : 0 < (37827671250151032905789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (129553157527 : Int) * 37827671250151032905789 ≤ (4457155457550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31096780323357132776197 rfl
  have hInt4 : (4457155457550000000000 : Int) * 1099511627776 < ((129553157527 : Int)+1) * 37827671250151032905789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6730890926793900129591 rfl
  have hBridge5 : (rdn q11EdgeS004G020082F04AtanRatio) = N3.frac (129553157527) 1099511627776 := root129_rdn_cert (129553157527 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082F04AtanDown = N3.frac (129553157527) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129553157527 : Int) * 1099511627776 = (129553157527 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G020082F04AtanRatio) = q11EdgeS004G020082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G020082F04AtanUp_exact : rup q11EdgeS004G020082F04AtanRatio = q11EdgeS004G020082F04AtanUp := by
  have hBridge1 : q11EdgeS004G020082F04AtanRatio = N3.frac (4457155457550000000000) (37827671250151032905789) := rfl
  have hInt2 : 0 < (37827671250151032905789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((129553157528 : Int)-1) * 37827671250151032905789 < (4457155457550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31096780323357132776196 rfl
  have hInt4 : (4457155457550000000000 : Int) * 1099511627776 ≤ (129553157528 : Int) * 37827671250151032905789 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6730890926793900129592 rfl
  have hBridge5 : (rup q11EdgeS004G020082F04AtanRatio) = N3.frac (129553157528) 1099511627776 := root129_rup_cert (129553157528 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082F04AtanUp = N3.frac (16194144691) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129553157528 : Int) * 137438953472 = (16194144691 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G020082F04AtanRatio) = q11EdgeS004G020082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G020082F04AtanH0 : Rat := ((8906430097902531049070424928198778420476284861906108152892650163482939645790801177097123700777314765927775265865757603136853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G020082F04AtanH1 : Rat := ((2446715872531258543169051393007669649315826427708069053755822052546792904975641749063250245151262203 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G020082F04AtanH2 : Rat := ((1212412354094751527038341091179697297348712518245040930642971271927103423413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G020082F04AtanH3 : Rat := ((143144030443116178695047978667928206687941108467999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G020082F04AtanH4 : Rat := ((13147127830133979830966375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G020082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082F04AtanP1 : Rat := ((16784020625215676755729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G020082F04AtanP2 : Rat := ((281703348347665236858023762284211786734321441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G020082F04AtanP3 : Rat := ((4728114808859529870270201813975600658848801969724521513051124285489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G020082F04AtanP4 : Rat := ((79356776470286026533107705917582940080742229338061579168074846366877497028635230712316481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G020082F04AtanP5 : Rat := ((1331925773027910781075199715638489699883750846092397527610998567537971100652048168920265142604004465344377869649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G020082F04AtanP6 : Rat := ((22355069645756788679824511913499707611748587107448311010050974030129283294982583317658807199485934908771453114031682142280760775969121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G020082F04AtanH6_exact : hsum (-q11EdgeS004G020082F04AtanDown ^ 2) 6 0 = q11EdgeS004G020082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G020082F04AtanDown = N3.frac (129553157527) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (129553157527 : Int) * (129553157527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16784020625215676755729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F04AtanDown ^ 2) = (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) := pow_two q11EdgeS004G020082F04AtanDown
  have hBridge8 : (q11EdgeS004G020082F04AtanDown ^ 2) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F04AtanDown ^ 2)) = N3.frac (-16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G020082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G020082F04AtanH5_exact : hsum (-q11EdgeS004G020082F04AtanDown ^ 2) 5 1 = q11EdgeS004G020082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G020082F04AtanDown = N3.frac (129553157527) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (129553157527 : Int) * (129553157527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16784020625215676755729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F04AtanDown ^ 2) = (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) := pow_two q11EdgeS004G020082F04AtanDown
  have hBridge8 : (q11EdgeS004G020082F04AtanDown ^ 2) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F04AtanDown ^ 2)) = N3.frac (-16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16784020625215676755729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F04AtanDown ^ 2)) * q11EdgeS004G020082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082F04AtanDown ^ 2)) * q11EdgeS004G020082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082F04AtanDown ^ 2)) * q11EdgeS004G020082F04AtanH6)) = q11EdgeS004G020082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F04AtanDown ^ 2) 5 0 q11EdgeS004G020082F04AtanH6 q11EdgeS004G020082F04AtanH5 q11EdgeS004G020082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_652f98c6fdd25c18 : q11EdgeS004G020082F04AtanH4 = N3.frac (13147127830133979830966375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G020082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F04AtanH4_exact : hsum (-q11EdgeS004G020082F04AtanDown ^ 2) 4 2 = q11EdgeS004G020082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G020082F04AtanDown = N3.frac (129553157527) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (129553157527 : Int) * (129553157527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16784020625215676755729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F04AtanDown ^ 2) = (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) := pow_two q11EdgeS004G020082F04AtanDown
  have hBridge8 : (q11EdgeS004G020082F04AtanDown ^ 2) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F04AtanDown ^ 2)) = N3.frac (-16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F04AtanH4 = N3.frac (13147127830133979830966375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_652f98c6fdd25c18
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16784020625215676755729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16784020625215676755729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F04AtanDown ^ 2)) * q11EdgeS004G020082F04AtanH5) = N3.frac (-16784020625215676755729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16784020625215676755729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13147127830133979830966375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082F04AtanDown ^ 2)) * q11EdgeS004G020082F04AtanH5)) = N3.frac (13147127830133979830966375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13147127830133979830966375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13147127830133979830966375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082F04AtanDown ^ 2)) * q11EdgeS004G020082F04AtanH5)) = q11EdgeS004G020082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F04AtanDown ^ 2) 4 1 q11EdgeS004G020082F04AtanH5 q11EdgeS004G020082F04AtanH4 q11EdgeS004G020082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3993b1033b1e133b : q11EdgeS004G020082F04AtanH3 = N3.frac (143144030443116178695047978667928206687941108467999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G020082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F04AtanH3_exact : hsum (-q11EdgeS004G020082F04AtanDown ^ 2) 3 3 = q11EdgeS004G020082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G020082F04AtanDown = N3.frac (129553157527) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (129553157527 : Int) * (129553157527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16784020625215676755729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F04AtanDown ^ 2) = (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) := pow_two q11EdgeS004G020082F04AtanDown
  have hBridge8 : (q11EdgeS004G020082F04AtanDown ^ 2) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F04AtanDown ^ 2)) = N3.frac (-16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F04AtanH3 = N3.frac (143144030443116178695047978667928206687941108467999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3993b1033b1e133b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F04AtanH4 = N3.frac (13147127830133979830966375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_652f98c6fdd25c18
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16784020625215676755729 : Int) * (13147127830133979830966375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-220661664663315743873831395854830322570887612375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F04AtanDown ^ 2)) * q11EdgeS004G020082F04AtanH4) = N3.frac (-220661664663315743873831395854830322570887612375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-220661664663315743873831395854830322570887612375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143144030443116178695047978667928206687941108467999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082F04AtanDown ^ 2)) * q11EdgeS004G020082F04AtanH4)) = N3.frac (143144030443116178695047978667928206687941108467999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143144030443116178695047978667928206687941108467999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143144030443116178695047978667928206687941108467999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082F04AtanDown ^ 2)) * q11EdgeS004G020082F04AtanH4)) = q11EdgeS004G020082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F04AtanDown ^ 2) 3 2 q11EdgeS004G020082F04AtanH4 q11EdgeS004G020082F04AtanH3 q11EdgeS004G020082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e39773e361d9ab8d : q11EdgeS004G020082F04AtanH2 = N3.frac (1212412354094751527038341091179697297348712518245040930642971271927103423413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G020082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F04AtanH2_exact : hsum (-q11EdgeS004G020082F04AtanDown ^ 2) 2 4 = q11EdgeS004G020082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G020082F04AtanDown = N3.frac (129553157527) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (129553157527 : Int) * (129553157527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16784020625215676755729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F04AtanDown ^ 2) = (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) := pow_two q11EdgeS004G020082F04AtanDown
  have hBridge8 : (q11EdgeS004G020082F04AtanDown ^ 2) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F04AtanDown ^ 2)) = N3.frac (-16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F04AtanH2 = N3.frac (1212412354094751527038341091179697297348712518245040930642971271927103423413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e39773e361d9ab8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F04AtanH3 = N3.frac (143144030443116178695047978667928206687941108467999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3993b1033b1e133b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16784020625215676755729 : Int) * (143144030443116178695047978667928206687941108467999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2402532359333762672576815367029046823946764457952601467060365113736416271 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F04AtanDown ^ 2)) * q11EdgeS004G020082F04AtanH3) = N3.frac (-2402532359333762672576815367029046823946764457952601467060365113736416271) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2402532359333762672576815367029046823946764457952601467060365113736416271 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212412354094751527038341091179697297348712518245040930642971271927103423413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082F04AtanDown ^ 2)) * q11EdgeS004G020082F04AtanH3)) = N3.frac (1212412354094751527038341091179697297348712518245040930642971271927103423413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212412354094751527038341091179697297348712518245040930642971271927103423413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212412354094751527038341091179697297348712518245040930642971271927103423413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082F04AtanDown ^ 2)) * q11EdgeS004G020082F04AtanH3)) = q11EdgeS004G020082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F04AtanDown ^ 2) 2 3 q11EdgeS004G020082F04AtanH3 q11EdgeS004G020082F04AtanH2 q11EdgeS004G020082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3411bd6ac630f4b8 : q11EdgeS004G020082F04AtanH1 = N3.frac (2446715872531258543169051393007669649315826427708069053755822052546792904975641749063250245151262203) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G020082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F04AtanH1_exact : hsum (-q11EdgeS004G020082F04AtanDown ^ 2) 1 5 = q11EdgeS004G020082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G020082F04AtanDown = N3.frac (129553157527) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (129553157527 : Int) * (129553157527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16784020625215676755729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F04AtanDown ^ 2) = (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) := pow_two q11EdgeS004G020082F04AtanDown
  have hBridge8 : (q11EdgeS004G020082F04AtanDown ^ 2) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F04AtanDown ^ 2)) = N3.frac (-16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F04AtanH1 = N3.frac (2446715872531258543169051393007669649315826427708069053755822052546792904975641749063250245151262203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3411bd6ac630f4b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F04AtanH2 = N3.frac (1212412354094751527038341091179697297348712518245040930642971271927103423413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e39773e361d9ab8d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16784020625215676755729 : Int) * (1212412354094751527038341091179697297348712518245040930642971271927103423413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-20349153957392601997198677618163043050297295613864895533011004487870878300998086213270965260483077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F04AtanDown ^ 2)) * q11EdgeS004G020082F04AtanH2) = N3.frac (-20349153957392601997198677618163043050297295613864895533011004487870878300998086213270965260483077) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-20349153957392601997198677618163043050297295613864895533011004487870878300998086213270965260483077 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2446715872531258543169051393007669649315826427708069053755822052546792904975641749063250245151262203 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082F04AtanDown ^ 2)) * q11EdgeS004G020082F04AtanH2)) = N3.frac (2446715872531258543169051393007669649315826427708069053755822052546792904975641749063250245151262203) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2446715872531258543169051393007669649315826427708069053755822052546792904975641749063250245151262203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2446715872531258543169051393007669649315826427708069053755822052546792904975641749063250245151262203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082F04AtanDown ^ 2)) * q11EdgeS004G020082F04AtanH2)) = q11EdgeS004G020082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F04AtanDown ^ 2) 1 4 q11EdgeS004G020082F04AtanH2 q11EdgeS004G020082F04AtanH1 q11EdgeS004G020082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_87b4811e55d47249 : q11EdgeS004G020082F04AtanH0 = N3.frac (8906430097902531049070424928198778420476284861906108152892650163482939645790801177097123700777314765927775265865757603136853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G020082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F04AtanH0_exact : hsum (-q11EdgeS004G020082F04AtanDown ^ 2) 0 6 = q11EdgeS004G020082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G020082F04AtanDown = N3.frac (129553157527) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (129553157527 : Int) * (129553157527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16784020625215676755729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F04AtanDown ^ 2) = (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) := pow_two q11EdgeS004G020082F04AtanDown
  have hBridge8 : (q11EdgeS004G020082F04AtanDown ^ 2) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F04AtanDown ^ 2)) = N3.frac (-16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F04AtanH0 = N3.frac (8906430097902531049070424928198778420476284861906108152892650163482939645790801177097123700777314765927775265865757603136853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87b4811e55d47249
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F04AtanH1 = N3.frac (2446715872531258543169051393007669649315826427708069053755822052546792904975641749063250245151262203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3411bd6ac630f4b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16784020625215676755729 : Int) * (2446715872531258543169051393007669649315826427708069053755822052546792904975641749063250245151262203 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-41065729668607214087335002791657724076145710247151319065584506930404364497553562294597448338362819997629225019812461410987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F04AtanDown ^ 2)) * q11EdgeS004G020082F04AtanH1) = N3.frac (-41065729668607214087335002791657724076145710247151319065584506930404364497553562294597448338362819997629225019812461410987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-41065729668607214087335002791657724076145710247151319065584506930404364497553562294597448338362819997629225019812461410987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8906430097902531049070424928198778420476284861906108152892650163482939645790801177097123700777314765927775265865757603136853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082F04AtanDown ^ 2)) * q11EdgeS004G020082F04AtanH1)) = N3.frac (8906430097902531049070424928198778420476284861906108152892650163482939645790801177097123700777314765927775265865757603136853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8906430097902531049070424928198778420476284861906108152892650163482939645790801177097123700777314765927775265865757603136853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8906430097902531049070424928198778420476284861906108152892650163482939645790801177097123700777314765927775265865757603136853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082F04AtanDown ^ 2)) * q11EdgeS004G020082F04AtanH1)) = q11EdgeS004G020082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F04AtanDown ^ 2) 0 5 q11EdgeS004G020082F04AtanH1 q11EdgeS004G020082F04AtanH0 q11EdgeS004G020082F04AtanH1_exact hBridge33
theorem q11EdgeS004G020082F04AtanP0_exact : (q11EdgeS004G020082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G020082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G020082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7e1767e3698dc612 : q11EdgeS004G020082F04AtanP1 = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G020082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F04AtanP1_exact : (q11EdgeS004G020082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G020082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G020082F04AtanP1 = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e1767e3698dc612
  have hBridge2 : q11EdgeS004G020082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082F04AtanDown = N3.frac (129553157527) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (129553157527 : Int) * (129553157527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16784020625215676755729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F04AtanDown ^ 2) = (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) := pow_two q11EdgeS004G020082F04AtanDown
  have hBridge10 : (q11EdgeS004G020082F04AtanDown ^ 2) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16784020625215676755729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16784020625215676755729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F04AtanP0 * (q11EdgeS004G020082F04AtanDown ^ 2)) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16784020625215676755729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16784020625215676755729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F04AtanP0 * (q11EdgeS004G020082F04AtanDown ^ 2)) = q11EdgeS004G020082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F04AtanDown ^ 2) 0 q11EdgeS004G020082F04AtanP0 q11EdgeS004G020082F04AtanP1 q11EdgeS004G020082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b72c08ac76cf2460 : q11EdgeS004G020082F04AtanP2 = N3.frac (281703348347665236858023762284211786734321441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G020082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F04AtanP2_exact : (q11EdgeS004G020082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G020082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G020082F04AtanP2 = N3.frac (281703348347665236858023762284211786734321441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b72c08ac76cf2460
  have hBridge2 : q11EdgeS004G020082F04AtanP1 = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e1767e3698dc612
  have hBridge3 : q11EdgeS004G020082F04AtanDown = N3.frac (129553157527) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (129553157527 : Int) * (129553157527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16784020625215676755729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F04AtanDown ^ 2) = (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) := pow_two q11EdgeS004G020082F04AtanDown
  have hBridge10 : (q11EdgeS004G020082F04AtanDown ^ 2) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16784020625215676755729 : Int) * (16784020625215676755729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (281703348347665236858023762284211786734321441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F04AtanP1 * (q11EdgeS004G020082F04AtanDown ^ 2)) = N3.frac (281703348347665236858023762284211786734321441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (281703348347665236858023762284211786734321441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (281703348347665236858023762284211786734321441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F04AtanP1 * (q11EdgeS004G020082F04AtanDown ^ 2)) = q11EdgeS004G020082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F04AtanDown ^ 2) 1 q11EdgeS004G020082F04AtanP1 q11EdgeS004G020082F04AtanP2 q11EdgeS004G020082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4f8a3d7ef719d00f : q11EdgeS004G020082F04AtanP3 = N3.frac (4728114808859529870270201813975600658848801969724521513051124285489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G020082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F04AtanP3_exact : (q11EdgeS004G020082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G020082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G020082F04AtanP3 = N3.frac (4728114808859529870270201813975600658848801969724521513051124285489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4f8a3d7ef719d00f
  have hBridge2 : q11EdgeS004G020082F04AtanP2 = N3.frac (281703348347665236858023762284211786734321441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b72c08ac76cf2460
  have hBridge3 : q11EdgeS004G020082F04AtanDown = N3.frac (129553157527) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (129553157527 : Int) * (129553157527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16784020625215676755729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F04AtanDown ^ 2) = (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) := pow_two q11EdgeS004G020082F04AtanDown
  have hBridge10 : (q11EdgeS004G020082F04AtanDown ^ 2) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (281703348347665236858023762284211786734321441 : Int) * (16784020625215676755729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4728114808859529870270201813975600658848801969724521513051124285489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F04AtanP2 * (q11EdgeS004G020082F04AtanDown ^ 2)) = N3.frac (4728114808859529870270201813975600658848801969724521513051124285489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4728114808859529870270201813975600658848801969724521513051124285489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4728114808859529870270201813975600658848801969724521513051124285489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F04AtanP2 * (q11EdgeS004G020082F04AtanDown ^ 2)) = q11EdgeS004G020082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F04AtanDown ^ 2) 2 q11EdgeS004G020082F04AtanP2 q11EdgeS004G020082F04AtanP3 q11EdgeS004G020082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4bd018bced109331 : q11EdgeS004G020082F04AtanP4 = N3.frac (79356776470286026533107705917582940080742229338061579168074846366877497028635230712316481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G020082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F04AtanP4_exact : (q11EdgeS004G020082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G020082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G020082F04AtanP4 = N3.frac (79356776470286026533107705917582940080742229338061579168074846366877497028635230712316481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4bd018bced109331
  have hBridge2 : q11EdgeS004G020082F04AtanP3 = N3.frac (4728114808859529870270201813975600658848801969724521513051124285489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4f8a3d7ef719d00f
  have hBridge3 : q11EdgeS004G020082F04AtanDown = N3.frac (129553157527) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (129553157527 : Int) * (129553157527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16784020625215676755729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F04AtanDown ^ 2) = (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) := pow_two q11EdgeS004G020082F04AtanDown
  have hBridge10 : (q11EdgeS004G020082F04AtanDown ^ 2) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4728114808859529870270201813975600658848801969724521513051124285489 : Int) * (16784020625215676755729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (79356776470286026533107705917582940080742229338061579168074846366877497028635230712316481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F04AtanP3 * (q11EdgeS004G020082F04AtanDown ^ 2)) = N3.frac (79356776470286026533107705917582940080742229338061579168074846366877497028635230712316481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79356776470286026533107705917582940080742229338061579168074846366877497028635230712316481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (79356776470286026533107705917582940080742229338061579168074846366877497028635230712316481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F04AtanP3 * (q11EdgeS004G020082F04AtanDown ^ 2)) = q11EdgeS004G020082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F04AtanDown ^ 2) 3 q11EdgeS004G020082F04AtanP3 q11EdgeS004G020082F04AtanP4 q11EdgeS004G020082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_53ba73b1a0451d8a : q11EdgeS004G020082F04AtanP5 = N3.frac (1331925773027910781075199715638489699883750846092397527610998567537971100652048168920265142604004465344377869649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G020082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F04AtanP5_exact : (q11EdgeS004G020082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G020082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G020082F04AtanP5 = N3.frac (1331925773027910781075199715638489699883750846092397527610998567537971100652048168920265142604004465344377869649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_53ba73b1a0451d8a
  have hBridge2 : q11EdgeS004G020082F04AtanP4 = N3.frac (79356776470286026533107705917582940080742229338061579168074846366877497028635230712316481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4bd018bced109331
  have hBridge3 : q11EdgeS004G020082F04AtanDown = N3.frac (129553157527) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (129553157527 : Int) * (129553157527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16784020625215676755729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F04AtanDown ^ 2) = (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) := pow_two q11EdgeS004G020082F04AtanDown
  have hBridge10 : (q11EdgeS004G020082F04AtanDown ^ 2) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79356776470286026533107705917582940080742229338061579168074846366877497028635230712316481 : Int) * (16784020625215676755729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1331925773027910781075199715638489699883750846092397527610998567537971100652048168920265142604004465344377869649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F04AtanP4 * (q11EdgeS004G020082F04AtanDown ^ 2)) = N3.frac (1331925773027910781075199715638489699883750846092397527610998567537971100652048168920265142604004465344377869649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1331925773027910781075199715638489699883750846092397527610998567537971100652048168920265142604004465344377869649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1331925773027910781075199715638489699883750846092397527610998567537971100652048168920265142604004465344377869649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F04AtanP4 * (q11EdgeS004G020082F04AtanDown ^ 2)) = q11EdgeS004G020082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F04AtanDown ^ 2) 4 q11EdgeS004G020082F04AtanP4 q11EdgeS004G020082F04AtanP5 q11EdgeS004G020082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b04b40fc5ea2aa06 : q11EdgeS004G020082F04AtanP6 = N3.frac (22355069645756788679824511913499707611748587107448311010050974030129283294982583317658807199485934908771453114031682142280760775969121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G020082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F04AtanP6_exact : (q11EdgeS004G020082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G020082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G020082F04AtanP6 = N3.frac (22355069645756788679824511913499707611748587107448311010050974030129283294982583317658807199485934908771453114031682142280760775969121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b04b40fc5ea2aa06
  have hBridge2 : q11EdgeS004G020082F04AtanP5 = N3.frac (1331925773027910781075199715638489699883750846092397527610998567537971100652048168920265142604004465344377869649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_53ba73b1a0451d8a
  have hBridge3 : q11EdgeS004G020082F04AtanDown = N3.frac (129553157527) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (129553157527 : Int) * (129553157527 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16784020625215676755729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F04AtanDown ^ 2) = (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanDown) := pow_two q11EdgeS004G020082F04AtanDown
  have hBridge10 : (q11EdgeS004G020082F04AtanDown ^ 2) = N3.frac (16784020625215676755729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1331925773027910781075199715638489699883750846092397527610998567537971100652048168920265142604004465344377869649 : Int) * (16784020625215676755729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (22355069645756788679824511913499707611748587107448311010050974030129283294982583317658807199485934908771453114031682142280760775969121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F04AtanP5 * (q11EdgeS004G020082F04AtanDown ^ 2)) = N3.frac (22355069645756788679824511913499707611748587107448311010050974030129283294982583317658807199485934908771453114031682142280760775969121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22355069645756788679824511913499707611748587107448311010050974030129283294982583317658807199485934908771453114031682142280760775969121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (22355069645756788679824511913499707611748587107448311010050974030129283294982583317658807199485934908771453114031682142280760775969121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F04AtanP5 * (q11EdgeS004G020082F04AtanDown ^ 2)) = q11EdgeS004G020082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F04AtanDown ^ 2) 5 q11EdgeS004G020082F04AtanP5 q11EdgeS004G020082F04AtanP6 q11EdgeS004G020082F04AtanP5_exact hBridge19
def q11EdgeS004G020082F04AtanSeries : QI := ⟨((18134044260168441913473269845054679148760502621610444103831843618946366592292466996552922863299815230701244411829677009247814982727081522468018474119656884976273 : Rat) / (45045 * 2 ^ 520)), ((18134044260329131534047506147460864196611949222472276315402042205354093208208249983352490289059283611462320094328463982884686033645195483671634789834053741659503 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G020082F04AtanShifted : QI := ⟨((18134044260168441913473269845054679148760502621610444103831843618946366592292466996552922863299815230701244411829677009247814982727081522468018474119656884976273 : Rat) / (45045 * 2 ^ 520)), ((18134044260329131534047506147460864196611949222472276315402042205354093208208249983352490289059283611462320094328463982884686033645195483671634789834053741659503 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G020082F04AtanPositive : QI := ⟨((4286395150419098067367283809125233007948311237345553625263888362967997910355673355436415207158933395066501928341804200751463300030781649266516831554955057049607952726946780557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4286395150422162978663123086944058602552419015982455206174570142240937870765433201229130268489725572704188227284995252705909173897524490974305713154152729840794733518437968499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G020082F04AtanValue : QI := ⟨((1598150270207 : Rat) / 1099511627776), ((1598150270209 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bdf9a5966b4a6ebf : q11EdgeS004G020082F04AtanSeries.lo = N3.frac (18134044260168441913473269845054679148760502621610444103831843618946366592292466996552922863299815230701244411829677009247814982727081522468018474119656884976273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ebb87125b1dce2e5 : q11EdgeS004G020082F04AtanSeries.hi = N3.frac (18134044260329131534047506147460864196611949222472276315402042205354093208208249983352490289059283611462320094328463982884686033645195483671634789834053741659503) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F04AtanSeries_exact : atser q11EdgeS004G020082F04AtanRatio = q11EdgeS004G020082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G020082F04AtanRatio q11EdgeS004G020082F04AtanDown q11EdgeS004G020082F04AtanUp q11EdgeS004G020082F04AtanH0 q11EdgeS004G020082F04AtanP6 q11EdgeS004G020082F04AtanSeries
    q11EdgeS004G020082F04AtanDown_exact q11EdgeS004G020082F04AtanUp_exact q11EdgeS004G020082F04AtanH0_exact q11EdgeS004G020082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F04AtanDown = N3.frac (129553157527) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G020082F04AtanUp = N3.frac (16194144691) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G020082F04AtanH0 = N3.frac (8906430097902531049070424928198778420476284861906108152892650163482939645790801177097123700777314765927775265865757603136853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87b4811e55d47249
  have hBridge7 : q11EdgeS004G020082F04AtanP6 = N3.frac (22355069645756788679824511913499707611748587107448311010050974030129283294982583317658807199485934908771453114031682142280760775969121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b04b40fc5ea2aa06
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (129553157527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129553157527 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G020082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (129553157527 : Int) * (8906430097902531049070424928198778420476284861906108152892650163482939645790801177097123700777314765927775265865757603136853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1153856141476780637292229327639764005076932375082247471015200507350207582908169247384000691385408672218304201323360800794386666048042531 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanH0) = N3.frac (1153856141476780637292229327639764005076932375082247471015200507350207582908169247384000691385408672218304201323360800794386666048042531) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (129553157527 : Int) * (22355069645756788679824511913499707611748587107448311010050974030129283294982583317658807199485934908771453114031682142280760775969121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2896169859343785330966955358645515818093305661450932311295222318825125082890488225274053729953923038656936439322841210647692227870530289000723767 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanP6) = N3.frac (2896169859343785330966955358645515818093305661450932311295222318825125082890488225274053729953923038656936439322841210647692227870530289000723767) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2896169859343785330966955358645515818093305661450932311295222318825125082890488225274053729953923038656936439322841210647692227870530289000723767 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2896169859343785330966955358645515818093305661450932311295222318825125082890488225274053729953923038656936439322841210647692227870530289000723767 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanP6) / (13 : Rat)) = N3.frac (2896169859343785330966955358645515818093305661450932311295222318825125082890488225274053729953923038656936439322841210647692227870530289000723767) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1153856141476780637292229327639764005076932375082247471015200507350207582908169247384000691385408672218304201323360800794386666048042531 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2896169859343785330966955358645515818093305661450932311295222318825125082890488225274053729953923038656936439322841210647692227870530289000723767 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18134044260168441913473269845054679148760502621610444103831843618946366592292466996552922863299815230701244411829677009247814982727081522468018474119656884976273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanH0) - ((q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanP6) / (13 : Rat))) = N3.frac (18134044260168441913473269845054679148760502621610444103831843618946366592292466996552922863299815230701244411829677009247814982727081522468018474119656884976273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1153856141476780637292229327639764005076932375082247471015200507350207582908169247384000691385408672218304201323360800794386666048042531 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2896169859343785330966955358645515818093305661450932311295222318825125082890488225274053729953923038656936439322841210647692227870530289000723767 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18134044260188512370598522277398280149395916046229830712065698579863642482961925113377353946700964423049825098487569578772322272316870029607161249022431900681583 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanH0) + ((q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanP6) / (13 : Rat))) = N3.frac (18134044260188512370598522277398280149395916046229830712065698579863642482961925113377353946700964423049825098487569578772322272316870029607161249022431900681583) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16194144691 : Int) * 1099511627776 - (129553157527 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G020082F04AtanUp - q11EdgeS004G020082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((18134044260188512370598522277398280149395916046229830712065698579863642482961925113377353946700964423049825098487569578772322272316870029607161249022431900681583 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18134044260329131534047506147460864196611949222472276315402042205354093208208249983352490289059283611462320094328463982884686033645195483671634789834053741659503 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanH0) + ((q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G020082F04AtanUp - q11EdgeS004G020082F04AtanDown)) = N3.frac (18134044260329131534047506147460864196611949222472276315402042205354093208208249983352490289059283611462320094328463982884686033645195483671634789834053741659503) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G020082F04AtanSeries.lo = N3.frac (18134044260168441913473269845054679148760502621610444103831843618946366592292466996552922863299815230701244411829677009247814982727081522468018474119656884976273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdf9a5966b4a6ebf
  have hBridge52 : q11EdgeS004G020082F04AtanSeries.hi = N3.frac (18134044260329131534047506147460864196611949222472276315402042205354093208208249983352490289059283611462320094328463982884686033645195483671634789834053741659503) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebb87125b1dce2e5
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (18134044260168441913473269845054679148760502621610444103831843618946366592292466996552922863299815230701244411829677009247814982727081522468018474119656884976273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18134044260168441913473269845054679148760502621610444103831843618946366592292466996552922863299815230701244411829677009247814982727081522468018474119656884976273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanH0) - ((q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanP6) / (13 : Rat))) = q11EdgeS004G020082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (18134044260329131534047506147460864196611949222472276315402042205354093208208249983352490289059283611462320094328463982884686033645195483671634789834053741659503 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18134044260329131534047506147460864196611949222472276315402042205354093208208249983352490289059283611462320094328463982884686033645195483671634789834053741659503 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanH0) + ((q11EdgeS004G020082F04AtanDown * q11EdgeS004G020082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G020082F04AtanUp - q11EdgeS004G020082F04AtanDown)) = q11EdgeS004G020082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_00737219959a9bcf : q11EdgeS004G020082F04AtanShifted.lo = N3.frac (18134044260168441913473269845054679148760502621610444103831843618946366592292466996552922863299815230701244411829677009247814982727081522468018474119656884976273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_512ef10ea28f3ff1 : q11EdgeS004G020082F04AtanShifted.hi = N3.frac (18134044260329131534047506147460864196611949222472276315402042205354093208208249983352490289059283611462320094328463982884686033645195483671634789834053741659503) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F04AtanShifted_exact : atanS q11EdgeS004G020082F04AtanReduced = q11EdgeS004G020082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G020082F04AtanReduced q11EdgeS004G020082F04AtanRatio q11EdgeS004G020082F04AtanIndex q11EdgeS004G020082F04AtanSeries q11EdgeS004G020082F04AtanShifted
    q11EdgeS004G020082F04AtanIndex_exact q11EdgeS004G020082F04AtanRatio_exact q11EdgeS004G020082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F04AtanSeries.lo = N3.frac (18134044260168441913473269845054679148760502621610444103831843618946366592292466996552922863299815230701244411829677009247814982727081522468018474119656884976273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdf9a5966b4a6ebf
  have hBridge5 : q11EdgeS004G020082F04AtanSeries.hi = N3.frac (18134044260329131534047506147460864196611949222472276315402042205354093208208249983352490289059283611462320094328463982884686033645195483671634789834053741659503) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebb87125b1dce2e5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18134044260168441913473269845054679148760502621610444103831843618946366592292466996552922863299815230701244411829677009247814982727081522468018474119656884976273 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18134044260168441913473269845054679148760502621610444103831843618946366592292466996552922863299815230701244411829677009247814982727081522468018474119656884976273 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G020082F04AtanSeries.lo) = N3.frac (18134044260168441913473269845054679148760502621610444103831843618946366592292466996552922863299815230701244411829677009247814982727081522468018474119656884976273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18134044260329131534047506147460864196611949222472276315402042205354093208208249983352490289059283611462320094328463982884686033645195483671634789834053741659503 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18134044260329131534047506147460864196611949222472276315402042205354093208208249983352490289059283611462320094328463982884686033645195483671634789834053741659503 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G020082F04AtanSeries.hi) = N3.frac (18134044260329131534047506147460864196611949222472276315402042205354093208208249983352490289059283611462320094328463982884686033645195483671634789834053741659503) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G020082F04AtanShifted.lo = N3.frac (18134044260168441913473269845054679148760502621610444103831843618946366592292466996552922863299815230701244411829677009247814982727081522468018474119656884976273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00737219959a9bcf
  have hBridge17 : q11EdgeS004G020082F04AtanShifted.hi = N3.frac (18134044260329131534047506147460864196611949222472276315402042205354093208208249983352490289059283611462320094328463982884686033645195483671634789834053741659503) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_512ef10ea28f3ff1
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (18134044260168441913473269845054679148760502621610444103831843618946366592292466996552922863299815230701244411829677009247814982727081522468018474119656884976273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18134044260168441913473269845054679148760502621610444103831843618946366592292466996552922863299815230701244411829677009247814982727081522468018474119656884976273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G020082F04AtanSeries.lo) = q11EdgeS004G020082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (18134044260329131534047506147460864196611949222472276315402042205354093208208249983352490289059283611462320094328463982884686033645195483671634789834053741659503 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18134044260329131534047506147460864196611949222472276315402042205354093208208249983352490289059283611462320094328463982884686033645195483671634789834053741659503 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G020082F04AtanSeries.hi) = q11EdgeS004G020082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G020082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_001b8923701b0e11 : q11EdgeS004G020082F04AtanPositive.lo = N3.frac (4286395150419098067367283809125233007948311237345553625263888362967997910355673355436415207158933395066501928341804200751463300030781649266516831554955057049607952726946780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7f4c702baba534c : q11EdgeS004G020082F04AtanPositive.hi = N3.frac (4286395150422162978663123086944058602552419015982455206174570142240937870765433201229130268489725572704188227284995252705909173897524490974305713154152729840794733518437968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F04AtanPositive_exact : atanP q11EdgeS004G020082F04AtanMagnitude = q11EdgeS004G020082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G020082F04AtanMagnitude q11EdgeS004G020082F04AtanReduced q11EdgeS004G020082F04AtanShifted q11EdgeS004G020082F04AtanPositive
    q11EdgeS004G020082F04AtanReduced_exact q11EdgeS004G020082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F04AtanMagnitude = N3.frac (37827671250151032905789) (4457155457550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt7 : (1 : Int) * 4457155457550000000000 < (37827671250151032905789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33370515792601032905788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G020082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G020082F04AtanShifted.lo = N3.frac (18134044260168441913473269845054679148760502621610444103831843618946366592292466996552922863299815230701244411829677009247814982727081522468018474119656884976273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00737219959a9bcf
  have hBridge24 : q11EdgeS004G020082F04AtanShifted.hi = N3.frac (18134044260329131534047506147460864196611949222472276315402042205354093208208249983352490289059283611462320094328463982884686033645195483671634789834053741659503) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_512ef10ea28f3ff1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (18134044260329131534047506147460864196611949222472276315402042205354093208208249983352490289059283611462320094328463982884686033645195483671634789834053741659503 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4286395150419098067367283809125233007948311237345553625263888362967997910355673355436415207158933395066501928341804200751463300030781649266516831554955057049607952726946780557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082F04AtanShifted.hi) = N3.frac (4286395150419098067367283809125233007948311237345553625263888362967997910355673355436415207158933395066501928341804200751463300030781649266516831554955057049607952726946780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (18134044260168441913473269845054679148760502621610444103831843618946366592292466996552922863299815230701244411829677009247814982727081522468018474119656884976273 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4286395150422162978663123086944058602552419015982455206174570142240937870765433201229130268489725572704188227284995252705909173897524490974305713154152729840794733518437968499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082F04AtanShifted.lo) = N3.frac (4286395150422162978663123086944058602552419015982455206174570142240937870765433201229130268489725572704188227284995252705909173897524490974305713154152729840794733518437968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G020082F04AtanPositive.lo = N3.frac (4286395150419098067367283809125233007948311237345553625263888362967997910355673355436415207158933395066501928341804200751463300030781649266516831554955057049607952726946780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_001b8923701b0e11
  have hBridge46 : q11EdgeS004G020082F04AtanPositive.hi = N3.frac (4286395150422162978663123086944058602552419015982455206174570142240937870765433201229130268489725572704188227284995252705909173897524490974305713154152729840794733518437968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7f4c702baba534c
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4286395150419098067367283809125233007948311237345553625263888362967997910355673355436415207158933395066501928341804200751463300030781649266516831554955057049607952726946780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4286395150419098067367283809125233007948311237345553625263888362967997910355673355436415207158933395066501928341804200751463300030781649266516831554955057049607952726946780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082F04AtanShifted.hi) = q11EdgeS004G020082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4286395150422162978663123086944058602552419015982455206174570142240937870765433201229130268489725572704188227284995252705909173897524490974305713154152729840794733518437968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4286395150422162978663123086944058602552419015982455206174570142240937870765433201229130268489725572704188227284995252705909173897524490974305713154152729840794733518437968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082F04AtanShifted.lo) = q11EdgeS004G020082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G020082F04AtanValue_exact : atanI q11EdgeS004G020082F04AtanArgument = q11EdgeS004G020082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G020082F04AtanArgument q11EdgeS004G020082F04AtanMagnitude q11EdgeS004G020082F04AtanPositive q11EdgeS004G020082F04AtanValue
    q11EdgeS004G020082F04AtanMagnitude_exact q11EdgeS004G020082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F04AtanArgument = N3.frac (37827671250151032905789) (4457155457550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt7 : (0 : Int) * 4457155457550000000000 ≤ (37827671250151032905789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37827671250151032905789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G020082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082F04AtanPositive.lo = N3.frac (4286395150419098067367283809125233007948311237345553625263888362967997910355673355436415207158933395066501928341804200751463300030781649266516831554955057049607952726946780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_001b8923701b0e11
  have hBridge10 : q11EdgeS004G020082F04AtanPositive.hi = N3.frac (4286395150422162978663123086944058602552419015982455206174570142240937870765433201229130268489725572704188227284995252705909173897524490974305713154152729840794733518437968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7f4c702baba534c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1598150270207 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4286395150419098067367283809125233007948311237345553625263888362967997910355673355436415207158933395066501928341804200751463300030781649266516831554955057049607952726946780557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 355231424212134797801152579203787098755823090155090162343975489104569819804572840099131269618245313094209744826792068870083146287581253343265669000366536640112748749737951232 rfl
  have hInt13 : (4286395150419098067367283809125233007948311237345553625263888362967997910355673355436415207158933395066501928341804200751463300030781649266516831554955057049607952726946780557 : Int) * 1099511627776 < ((1598150270207 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2593766174441499412893730018668196977476149729125106906501521704413237117376398466395206756558161742083024068903726799102120680134606897258478001504902301759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS004G020082F04AtanPositive.lo) = N3.frac (1598150270207) 1099511627776 := root129_rdn_cert (1598150270207 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1598150270209 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4286395150422162978663123086944058602552419015982455206174570142240937870765433201229130268489725572704188227284995252705909173897524490974305713154152729840794733518437968499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 776139433435794437759490321145429007726985959086384687832631954838806887414483699975773269422047171397918017286842176207080517192250047629889224723900393145878453218101428223 rfl
  have hInt17 : (4286395150422162978663123086944058602552419015982455206174570142240937870765433201229130268489725572704188227284995252705909173897524490974305713154152729840794733518437968499 : Int) * 1099511627776 ≤ (1598150270209 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2172858165217839772935392276726555068504986860193812381012865238679000049766487606518564756754359883779315796443676691765123309229938102971854445781368445254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS004G020082F04AtanPositive.hi) = N3.frac (1598150270209) 1099511627776 := root129_rup_cert (1598150270209 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G020082F04AtanValue.lo = N3.frac (1598150270207) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G020082F04AtanValue.hi = N3.frac (1598150270209) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1598150270207 : Int) * 1099511627776 = (1598150270207 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G020082F04AtanPositive.lo) = q11EdgeS004G020082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1598150270209 : Int) * 1099511627776 = (1598150270209 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G020082F04AtanPositive.hi) = q11EdgeS004G020082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G020082F04 : EV := ⟨⟨((7662009401113 : Rat) / 1099511627776), ((7662009406533 : Rat) / 1099511627776)⟩, ⟨((2077421257585 : Rat) / 1099511627776), ((4154842516819 : Rat) / 2199023255552)⟩, ⟨((1598150270207 : Rat) / 1099511627776), ((1598150270209 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G020082F04AtU_exact : edge q11EdgeS004G020082F04U q11EdgeS004G020082Y = q11EdgeS004G020082F04 := by
  refine q11Edge082_exact q11EdgeS004G020082F04U q11EdgeS004G020082Y q11EdgeS004G020082F04LogArgument q11EdgeS004G020082F04AtanArgument q11EdgeS004G020082F04LogValue q11EdgeS004G020082F04AtanValue q11EdgeS004G020082F04
    q11EdgeS004G020082F04LogArgument_exact q11EdgeS004G020082F04AtanArgument_exact q11EdgeS004G020082F04LogValue_exact q11EdgeS004G020082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F04U = N3.frac (37827671250151032905789) (5757660409708729805000) := rfl
  have hBridge5 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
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
  have hInt17 : 0 < (5757660409708729805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5757660409708729804999 rfl
  have hInt18 : (0 : Int) * 5757660409708729805000 ≤ (37827671250151032905789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37827671250151032905789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G020082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1151532081941745961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151532081941745960 rfl
  have hInt22 : (0 : Int) * 1151532081941745961 ≤ (891431091510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 891431091510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G020082F04LogValue.lo = N3.frac (2077421257585) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G020082F04LogValue.hi = N3.frac (4154842516819) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2077421257585 : Int) * (1099511627776 : Int) = (2077421257585 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F04LogValue.lo) = N3.frac (2077421257585) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4154842516819 : Int) * (2199023255552 : Int) = (4154842516819 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F04LogValue.hi) = N3.frac (4154842516819) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G020082F04AtanValue.lo = N3.frac (1598150270207) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G020082F04AtanValue.hi = N3.frac (1598150270209) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2077421257585 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (977909629809 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F04LogValue.lo) - (1 : Rat)) = N3.frac (977909629809) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (37827671250151032905789 : Int) * (977909629809 : Int) * (6330614569260276581932917063680000 : Int) = (36992043988771748824239098563064301 : Int) * 5757660409708729805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F04LogValue.lo) - (1 : Rat))) = N3.frac (36992043988771748824239098563064301) (6330614569260276581932917063680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (891431091510000000 : Int) * (1598150270207 : Int) * (9891585264469182159270182912 : Int) = (11130006560684589403457578125 : Int) * 1151532081941745961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G020082Y * q11EdgeS004G020082F04AtanValue.lo) = N3.frac (11130006560684589403457578125) (9891585264469182159270182912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((36992043988771748824239098563064301 : Int) * 9891585264469182159270182912 + (11130006560684589403457578125 : Int) * 6330614569260276581932917063680000) * (6330614569260276581932917063680000 : Int) = (44115248187609886042451948563064301 : Int) * 6330614569260276581932917063680000 * 9891585264469182159270182912 := rfl
  have hBridge57 : ((q11EdgeS004G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F04AtanValue.lo)) = N3.frac (44115248187609886042451948563064301) (6330614569260276581932917063680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4154842516819 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1955819261267 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F04LogValue.hi) - (1 : Rat)) = N3.frac (1955819261267) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (37827671250151032905789 : Int) * (1955819261267 : Int) * (12661229138520553163865834127360000 : Int) = (73984088039921327539977250387774663 : Int) * 5757660409708729805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F04LogValue.hi) - (1 : Rat))) = N3.frac (73984088039921327539977250387774663) (12661229138520553163865834127360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (891431091510000000 : Int) * (1598150270209 : Int) * (9891585264469182159270182912 : Int) = (11130006560698518014262421875 : Int) * 1151532081941745961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G020082Y * q11EdgeS004G020082F04AtanValue.hi) = N3.frac (11130006560698518014262421875) (9891585264469182159270182912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((73984088039921327539977250387774663 : Int) * 9891585264469182159270182912 + (11130006560698518014262421875 : Int) * 12661229138520553163865834127360000) * (12661229138520553163865834127360000 : Int) = (88230496437615430598233150387774663 : Int) * 12661229138520553163865834127360000 * 9891585264469182159270182912 := rfl
  have hBridge77 : ((q11EdgeS004G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F04AtanValue.hi)) = N3.frac (88230496437615430598233150387774663) (12661229138520553163865834127360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6330614569260276581932917063680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7662009401113 : Int) * 6330614569260276581932917063680000 ≤ (44115248187609886042451948563064301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6015404449636055809958499189784576 rfl
  have hInt80 : (44115248187609886042451948563064301 : Int) * 1099511627776 < ((7662009401113 : Int)+1) * 6330614569260276581932917063680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315210119624220771974417873895423 rfl
  have hBridge81 : (rdn ((q11EdgeS004G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F04AtanValue.lo))) = N3.frac (7662009401113) 1099511627776 := root129_rdn_cert (7662009401113 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12661229138520553163865834127360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7662009406533 : Int)-1) * 12661229138520553163865834127360000 < (88230496437615430598233150387774663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5582165402473963381979621504319487 rfl
  have hInt84 : (88230496437615430598233150387774663 : Int) * 1099511627776 ≤ (7662009406533 : Int) * 12661229138520553163865834127360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7079063736046589781886212623040512 rfl
  have hBridge85 : (rup ((q11EdgeS004G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F04AtanValue.hi))) = N3.frac (7662009406533) 1099511627776 := root129_rup_cert (7662009406533 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G020082F04.g.lo = N3.frac (7662009401113) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7662009401113 : Int) * 1099511627776 = (7662009401113 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F04AtanValue.lo))) = q11EdgeS004G020082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G020082F04.g.hi = N3.frac (7662009406533) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7662009406533 : Int) * 1099511627776 = (7662009406533 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F04AtanValue.hi))) = q11EdgeS004G020082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G020082F04.l.lo = N3.frac (2077421257585) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2077421257585 : Int) * 1099511627776 = (2077421257585 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F04LogValue.lo) = q11EdgeS004G020082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G020082F04.l.hi = N3.frac (4154842516819) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4154842516819 : Int) * 2199023255552 = (4154842516819 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F04LogValue.hi) = q11EdgeS004G020082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G020082F04.a.lo = N3.frac (1598150270207) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1598150270207 : Int) * 1099511627776 = (1598150270207 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G020082F04AtanValue.lo = q11EdgeS004G020082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G020082F04.a.hi = N3.frac (1598150270209) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1598150270209 : Int) * 1099511627776 = (1598150270209 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G020082F04AtanValue.hi = q11EdgeS004G020082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G020082F04_exact : edge (q11EdgeS004G020082X + frequencyEdge 4) q11EdgeS004G020082Y = q11EdgeS004G020082F04 := by
  rw [q11EdgeS004G020082F04U_exact]
  exact q11EdgeS004G020082F04AtU_exact

end Li2Lean.P0.Q11Data
end
