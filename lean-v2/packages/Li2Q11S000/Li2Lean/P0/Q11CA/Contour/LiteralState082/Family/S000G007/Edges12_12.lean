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
def q11EdgeS000G007082F03U : Rat := ((29532554243716657401669 : Rat) / 5000165455763525405000)
def q11EdgeS000G007082F03LogArgument : Rat := ((872176098490914268108190460294500962403985561 : Rat) / 25001654585010863733774739594080414025000000)
def q11EdgeS000G007082F03AtanArgument : Rat := ((9844184747905552467223 : Rat) / 21955340650000000000)
theorem q11EdgeS000G007082F03U_exact : q11EdgeS000G007082X + frequencyEdge 3 = q11EdgeS000G007082F03U := by
  have hBridge1 : q11EdgeS000G007082X = N3.frac (12031975148544318484169) (5000165455763525405000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031975148544318484169 : Int) * 2 + (7 : Int) * 5000165455763525405000) * (5000165455763525405000 : Int) = (29532554243716657401669 : Int) * 5000165455763525405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G007082X + frequencyEdge 3) = N3.frac (29532554243716657401669) (5000165455763525405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G007082F03U = N3.frac (29532554243716657401669) (5000165455763525405000) := rfl
  have hInt9 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29532554243716657401669 : Int) * 5000165455763525405000 = (29532554243716657401669 : Int) * 5000165455763525405000 := rfl
  have hBridge12 : (q11EdgeS000G007082X + frequencyEdge 3) = q11EdgeS000G007082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G007082F03LogArgument_exact : q11EdgeS000G007082F03U ^ 2 + q11EdgeS000G007082Y ^ 2 = q11EdgeS000G007082F03LogArgument := by
  have hBridge1 : q11EdgeS000G007082F03U = N3.frac (29532554243716657401669) (5000165455763525405000) := rfl
  have hInt2 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29532554243716657401669 : Int) * (29532554243716657401669 : Int) * (25001654585010863733774739594080414025000000 : Int) = (872171760158066750226387960294500962403985561 : Int) * 5000165455763525405000 * 5000165455763525405000 := rfl
  have hBridge6 : (q11EdgeS000G007082F03U * q11EdgeS000G007082F03U) = N3.frac (872171760158066750226387960294500962403985561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F03U ^ 2) = (q11EdgeS000G007082F03U * q11EdgeS000G007082F03U) := pow_two q11EdgeS000G007082F03U
  have hBridge8 : (q11EdgeS000G007082F03U ^ 2) = N3.frac (872171760158066750226387960294500962403985561) (25001654585010863733774739594080414025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((872171760158066750226387960294500962403985561 : Int) * 1000066183400434549350989583763216561 + (173533313900715272100000000000000 : Int) * 25001654585010863733774739594080414025000000) * (25001654585010863733774739594080414025000000 : Int) = (872176098490914268108190460294500962403985561 : Int) * 25001654585010863733774739594080414025000000 * 1000066183400434549350989583763216561 := rfl
  have hBridge21 : ((q11EdgeS000G007082F03U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = N3.frac (872176098490914268108190460294500962403985561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G007082F03LogArgument = N3.frac (872176098490914268108190460294500962403985561) (25001654585010863733774739594080414025000000) := rfl
  have hInt23 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (872176098490914268108190460294500962403985561 : Int) * 25001654585010863733774739594080414025000000 = (872176098490914268108190460294500962403985561 : Int) * 25001654585010863733774739594080414025000000 := rfl
  have hBridge26 : ((q11EdgeS000G007082F03U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = q11EdgeS000G007082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G007082F03AtanArgument_exact : q11EdgeS000G007082F03U / q11EdgeS000G007082Y = q11EdgeS000G007082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G007082F03U = N3.frac (29532554243716657401669) (5000165455763525405000) := rfl
  have hBridge2 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13173204390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29532554243716657401669 : Int) * 1000033091152705081 * (21955340650000000000 : Int) = (9844184747905552467223 : Int) * 5000165455763525405000 * (13173204390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G007082F03U / q11EdgeS000G007082Y) = N3.frac (9844184747905552467223) (21955340650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G007082F03AtanArgument = N3.frac (9844184747905552467223) (21955340650000000000) := rfl
  have hInt10 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9844184747905552467223 : Int) * 21955340650000000000 = (9844184747905552467223 : Int) * 21955340650000000000 := rfl
  have hBridge13 : (q11EdgeS000G007082F03U / q11EdgeS000G007082Y) = q11EdgeS000G007082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G007082F03LogK : Int := 5
def q11EdgeS000G007082F03LogDown : Rat := ((299657593191 : Rat) / 274877906944)
def q11EdgeS000G007082F03LogUp : Rat := ((1198630372765 : Rat) / 1099511627776)
def q11EdgeS000G007082F03LogY : Rat := ((24779686247 : Rat) / 574535500135)
theorem q11EdgeS000G007082F03LogK_exact : logRed q11EdgeS000G007082F03LogArgument = q11EdgeS000G007082F03LogK := by
  have hBridge1 : q11EdgeS000G007082F03LogArgument = N3.frac (872176098490914268108190460294500962403985561) (25001654585010863733774739594080414025000000) := rfl
  have hInt2 : (25001654585010863733774739594080414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7078215014201420004020060767407061400727959 : Int) * 872176098490914268108190460294500962403985561 + (246921656099798618077715113068263919319197853 : Int) * 25001654585010863733774739594080414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G007082F03LogArgument.num = (872176098490914268108190460294500962403985561 : Int) ∧ q11EdgeS000G007082F03LogArgument.den = (25001654585010863733774739594080414025000000 : Nat) := N3.canonical hInt2 (-7078215014201420004020060767407061400727959) (246921656099798618077715113068263919319197853) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 872176098490914268108190460294500962403985561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (872176098490914268108190460294500962403985561 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 872176098490914268108190460294500962403985561 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25001654585010863733774739594080414025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25001654585010863733774739594080414025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25001654585010863733774739594080414025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (800052946720347639480791667010573248800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (872176098490914268108190460294500962403985561 : Int) * 1 * (800052946720347639480791667010573248800000000 : Int) = (872176098490914268108190460294500962403985561 : Int) * 25001654585010863733774739594080414025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G007082F03LogArgument / pow2z (5 : Int)) = N3.frac (872176098490914268108190460294500962403985561) (800052946720347639480791667010573248800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (800052946720347639480791667010573248800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800052946720347639480791667010573248799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (872176098490914268108190460294500962403985561 : Int) * 3 ≤ (4 : Int) * 800052946720347639480791667010573248800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 583683491408647753598595287158790107988043317 rfl
  have hBridge42 : (q11EdgeS000G007082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (800052946720347639480791667010573248800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800052946720347639480791667010573248799999999 rfl
  have hInt45 : (2 : Int) * 800052946720347639480791667010573248800000000 ≤ (872176098490914268108190460294500962403985561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016422402032047525362988046862356389611956683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G007082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G007082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G007082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 872176098490914268108190460294500962403985561 : Int) - (Nat.log2 25001654585010863733774739594080414025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G007082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G007082F03LogDown_exact : rdn (q11EdgeS000G007082F03LogArgument / pow2z q11EdgeS000G007082F03LogK) = q11EdgeS000G007082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G007082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G007082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F03LogArgument = N3.frac (872176098490914268108190460294500962403985561) (25001654585010863733774739594080414025000000) := rfl
  have hInt10 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800052946720347639480791667010573248800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872176098490914268108190460294500962403985561 : Int) * 1 * (800052946720347639480791667010573248800000000 : Int) = (872176098490914268108190460294500962403985561 : Int) * 25001654585010863733774739594080414025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F03LogArgument / pow2z q11EdgeS000G007082F03LogK) = N3.frac (872176098490914268108190460294500962403985561) (800052946720347639480791667010573248800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800052946720347639480791667010573248800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198630372764 : Int) * 800052946720347639480791667010573248800000000 ≤ (872176098490914268108190460294500962403985561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 719121699571377829533074775934226601910542336 rfl
  have hInt18 : (872176098490914268108190460294500962403985561 : Int) * 1099511627776 < ((1198630372764 : Int)+1) * 800052946720347639480791667010573248800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80931247148969809947716891076346646889457663 rfl
  have hBridge19 : (rdn (q11EdgeS000G007082F03LogArgument / pow2z q11EdgeS000G007082F03LogK)) = N3.frac (1198630372764) 1099511627776 := root129_rdn_cert (1198630372764 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082F03LogDown = N3.frac (299657593191) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198630372764 : Int) * 274877906944 = (299657593191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G007082F03LogArgument / pow2z q11EdgeS000G007082F03LogK)) = q11EdgeS000G007082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082F03LogUp_exact : rup (q11EdgeS000G007082F03LogArgument / pow2z q11EdgeS000G007082F03LogK) = q11EdgeS000G007082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G007082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G007082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F03LogArgument = N3.frac (872176098490914268108190460294500962403985561) (25001654585010863733774739594080414025000000) := rfl
  have hInt10 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800052946720347639480791667010573248800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872176098490914268108190460294500962403985561 : Int) * 1 * (800052946720347639480791667010573248800000000 : Int) = (872176098490914268108190460294500962403985561 : Int) * 25001654585010863733774739594080414025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F03LogArgument / pow2z q11EdgeS000G007082F03LogK) = N3.frac (872176098490914268108190460294500962403985561) (800052946720347639480791667010573248800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800052946720347639480791667010573248800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198630372765 : Int)-1) * 800052946720347639480791667010573248800000000 < (872176098490914268108190460294500962403985561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 719121699571377829533074775934226601910542335 rfl
  have hInt18 : (872176098490914268108190460294500962403985561 : Int) * 1099511627776 ≤ (1198630372765 : Int) * 800052946720347639480791667010573248800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80931247148969809947716891076346646889457664 rfl
  have hBridge19 : (rup (q11EdgeS000G007082F03LogArgument / pow2z q11EdgeS000G007082F03LogK)) = N3.frac (1198630372765) 1099511627776 := root129_rup_cert (1198630372765 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082F03LogUp = N3.frac (1198630372765) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198630372765 : Int) * 1099511627776 = (1198630372765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G007082F03LogArgument / pow2z q11EdgeS000G007082F03LogK)) = q11EdgeS000G007082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082F03LogY_exact : logCoordinate q11EdgeS000G007082F03LogDown = q11EdgeS000G007082F03LogY := by
  have hBridge1 : q11EdgeS000G007082F03LogDown = N3.frac (299657593191) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((299657593191 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (24779686247 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G007082F03LogDown - (1 : Rat)) = N3.frac (24779686247) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((299657593191 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (574535500135 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G007082F03LogDown + (1 : Rat)) = N3.frac (574535500135) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24779686247 : Int) * 274877906944 * (574535500135 : Int) = (24779686247 : Int) * 274877906944 * (574535500135 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G007082F03LogDown - (1 : Rat)) / (q11EdgeS000G007082F03LogDown + (1 : Rat))) = N3.frac (24779686247) (574535500135) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G007082F03LogDown = ((q11EdgeS000G007082F03LogDown - (1 : Rat)) / (q11EdgeS000G007082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G007082F03LogDown = N3.frac (24779686247) (574535500135) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G007082F03LogY = N3.frac (24779686247) (574535500135) := rfl
  have hInt23 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24779686247 : Int) * 574535500135 = (24779686247 : Int) * 574535500135 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G007082F03LogDown = q11EdgeS000G007082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G007082F03LogH0 : Rat := ((2717511736005707739386696348736265888419892312774218051636924577031170682796233883960135122464787721797677791630754420412 : Rat) / 2715825867755347364575576820467867325365391071200808334811571559173289500506151249048182563206567286854286158122626953125)
def q11EdgeS000G007082F03LogH1 : Rat := ((2745566868268119072861415257112718382922703118452669734973235333080281653824033150300631395259143 : Rat) / 8227505539756843734339195325553846229647031160784078362113253395006118987365031069623430208203125)
def q11EdgeS000G007082F03LogH2 : Rat := ((4991624926923495310943676728577383971524047692534756049877319300063542752 : Rat) / 24924958632446279273642985067308897253726756313938737765788133671857453125)
def q11EdgeS000G007082F03LogH3 : Rat := ((10802680066450351339412216486528045789064679301903 : Rat) / 75509346037768680359584819768564326636142430383125)
def q11EdgeS000G007082F03LogH4 : Rat := ((3636527745723618283705556 : Rat) / 32679013050622083916804275)
def q11EdgeS000G007082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082F03LogP1 : Rat := ((614032850499760945009 : Rat) / 330091040915374585018225)
def q11EdgeS000G007082F03LogP2 : Rat := ((377036341492861775014900093456288722010081 : Rat) / 108960095292595498354379249305287628623582150625)
def q11EdgeS000G007082F03LogP3 : Rat := ((231512699508863208695666535359490930160145033906556978584635729 : Rat) / 35966751273371254363121190573317312054439763800777399373431650320140625)
def q11EdgeS000G007082F03LogP4 : Rat := ((142156402806321881783679032705472284389780912376988317101352105508658977213065626561 : Rat) / 11872302366171491680143138997913198022578688543699968776498201147194976893744633578100187890625)
def q11EdgeS000G007082F03LogP5 : Rat := ((87288701231958041294563003177030973277493531314737318438440878018906855336883028998599603522060050784049 : Rat) / 3918940646111612358694916046851179401681660997403763830896928656815713564943941196317723756430833025763760689931640625)
def q11EdgeS000G007082F03LogP6 : Rat := ((53598130033881190992809823574158835261295262417775595842851058357845503658348582204951878184355059647871797767932859623361441 : Rat) / 1293607197160552747203929600414408587161130974089207185059955978957071821819840841951258705757803601531111938074401464292533754052519775390625)
theorem q11EdgeS000G007082F03LogH6_exact : hsum (q11EdgeS000G007082F03LogY ^ 2) 6 0 = q11EdgeS000G007082F03LogH6 := by
  have hBridge1 : q11EdgeS000G007082F03LogY = N3.frac (24779686247) (574535500135) := rfl
  have hInt2 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24779686247 : Int) * (24779686247 : Int) * (330091040915374585018225 : Int) = (614032850499760945009 : Int) * 574535500135 * 574535500135 := rfl
  have hBridge6 : (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) = N3.frac (614032850499760945009) (330091040915374585018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F03LogY ^ 2) = (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) := pow_two q11EdgeS000G007082F03LogY
  have hBridge8 : (q11EdgeS000G007082F03LogY ^ 2) = N3.frac (614032850499760945009) (330091040915374585018225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G007082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G007082F03LogH5_exact : hsum (q11EdgeS000G007082F03LogY ^ 2) 5 1 = q11EdgeS000G007082F03LogH5 := by
  have hBridge1 : q11EdgeS000G007082F03LogY = N3.frac (24779686247) (574535500135) := rfl
  have hInt2 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24779686247 : Int) * (24779686247 : Int) * (330091040915374585018225 : Int) = (614032850499760945009 : Int) * 574535500135 * 574535500135 := rfl
  have hBridge6 : (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) = N3.frac (614032850499760945009) (330091040915374585018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F03LogY ^ 2) = (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) := pow_two q11EdgeS000G007082F03LogY
  have hBridge8 : (q11EdgeS000G007082F03LogY ^ 2) = N3.frac (614032850499760945009) (330091040915374585018225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (614032850499760945009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 330091040915374585018225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G007082F03LogY ^ 2) * q11EdgeS000G007082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082F03LogY ^ 2) * q11EdgeS000G007082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082F03LogY ^ 2) * q11EdgeS000G007082F03LogH6)) = q11EdgeS000G007082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F03LogY ^ 2) 5 0 q11EdgeS000G007082F03LogH6 q11EdgeS000G007082F03LogH5 q11EdgeS000G007082F03LogH6_exact hBridge32
theorem q11EdgeS000G007082F03LogH4_exact : hsum (q11EdgeS000G007082F03LogY ^ 2) 4 2 = q11EdgeS000G007082F03LogH4 := by
  have hBridge1 : q11EdgeS000G007082F03LogY = N3.frac (24779686247) (574535500135) := rfl
  have hInt2 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24779686247 : Int) * (24779686247 : Int) * (330091040915374585018225 : Int) = (614032850499760945009 : Int) * 574535500135 * 574535500135 := rfl
  have hBridge6 : (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) = N3.frac (614032850499760945009) (330091040915374585018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F03LogY ^ 2) = (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) := pow_two q11EdgeS000G007082F03LogY
  have hBridge8 : (q11EdgeS000G007082F03LogY ^ 2) = N3.frac (614032850499760945009) (330091040915374585018225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F03LogH4 = N3.frac (3636527745723618283705556) (32679013050622083916804275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3631001450069120435200475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (614032850499760945009 : Int) * (1 : Int) * (3631001450069120435200475 : Int) = (614032850499760945009 : Int) * 330091040915374585018225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G007082F03LogY ^ 2) * q11EdgeS000G007082F03LogH5) = N3.frac (614032850499760945009) (3631001450069120435200475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3631001450069120435200475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32679013050622083916804275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3631001450069120435200475 + (614032850499760945009 : Int) * 9) * (32679013050622083916804275 : Int) = (3636527745723618283705556 : Int) * 9 * 3631001450069120435200475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082F03LogY ^ 2) * q11EdgeS000G007082F03LogH5)) = N3.frac (3636527745723618283705556) (32679013050622083916804275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32679013050622083916804275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32679013050622083916804275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3636527745723618283705556 : Int) * 32679013050622083916804275 = (3636527745723618283705556 : Int) * 32679013050622083916804275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082F03LogY ^ 2) * q11EdgeS000G007082F03LogH5)) = q11EdgeS000G007082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F03LogY ^ 2) 4 1 q11EdgeS000G007082F03LogH5 q11EdgeS000G007082F03LogH4 q11EdgeS000G007082F03LogH5_exact hBridge32
theorem q11EdgeS000G007082F03LogH3_exact : hsum (q11EdgeS000G007082F03LogY ^ 2) 3 3 = q11EdgeS000G007082F03LogH3 := by
  have hBridge1 : q11EdgeS000G007082F03LogY = N3.frac (24779686247) (574535500135) := rfl
  have hInt2 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24779686247 : Int) * (24779686247 : Int) * (330091040915374585018225 : Int) = (614032850499760945009 : Int) * 574535500135 * 574535500135 := rfl
  have hBridge6 : (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) = N3.frac (614032850499760945009) (330091040915374585018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F03LogY ^ 2) = (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) := pow_two q11EdgeS000G007082F03LogY
  have hBridge8 : (q11EdgeS000G007082F03LogY ^ 2) = N3.frac (614032850499760945009) (330091040915374585018225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F03LogH3 = N3.frac (10802680066450351339412216486528045789064679301903) (75509346037768680359584819768564326636142430383125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F03LogH4 = N3.frac (3636527745723618283705556) (32679013050622083916804275) := rfl
  have hInt19 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32679013050622083916804275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10787049433966954337083545681223475233734632911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (614032850499760945009 : Int) * (3636527745723618283705556 : Int) * (10787049433966954337083545681223475233734632911875 : Int) = (2232947497628143189810115043510079332863770004 : Int) * 330091040915374585018225 * 32679013050622083916804275 := rfl
  have hBridge23 : ((q11EdgeS000G007082F03LogY ^ 2) * q11EdgeS000G007082F03LogH4) = N3.frac (2232947497628143189810115043510079332863770004) (10787049433966954337083545681223475233734632911875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10787049433966954337083545681223475233734632911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (75509346037768680359584819768564326636142430383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10787049433966954337083545681223475233734632911875 + (2232947497628143189810115043510079332863770004 : Int) * 7) * (75509346037768680359584819768564326636142430383125 : Int) = (10802680066450351339412216486528045789064679301903 : Int) * 7 * 10787049433966954337083545681223475233734632911875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082F03LogY ^ 2) * q11EdgeS000G007082F03LogH4)) = N3.frac (10802680066450351339412216486528045789064679301903) (75509346037768680359584819768564326636142430383125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75509346037768680359584819768564326636142430383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75509346037768680359584819768564326636142430383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10802680066450351339412216486528045789064679301903 : Int) * 75509346037768680359584819768564326636142430383125 = (10802680066450351339412216486528045789064679301903 : Int) * 75509346037768680359584819768564326636142430383125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082F03LogY ^ 2) * q11EdgeS000G007082F03LogH4)) = q11EdgeS000G007082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F03LogY ^ 2) 3 2 q11EdgeS000G007082F03LogH4 q11EdgeS000G007082F03LogH3 q11EdgeS000G007082F03LogH4_exact hBridge32
theorem q11EdgeS000G007082F03LogH2_exact : hsum (q11EdgeS000G007082F03LogY ^ 2) 2 4 = q11EdgeS000G007082F03LogH2 := by
  have hBridge1 : q11EdgeS000G007082F03LogY = N3.frac (24779686247) (574535500135) := rfl
  have hInt2 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24779686247 : Int) * (24779686247 : Int) * (330091040915374585018225 : Int) = (614032850499760945009 : Int) * 574535500135 * 574535500135 := rfl
  have hBridge6 : (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) = N3.frac (614032850499760945009) (330091040915374585018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F03LogY ^ 2) = (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) := pow_two q11EdgeS000G007082F03LogY
  have hBridge8 : (q11EdgeS000G007082F03LogY ^ 2) = N3.frac (614032850499760945009) (330091040915374585018225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F03LogH2 = N3.frac (4991624926923495310943676728577383971524047692534756049877319300063542752) (24924958632446279273642985067308897253726756313938737765788133671857453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F03LogH3 = N3.frac (10802680066450351339412216486528045789064679301903) (75509346037768680359584819768564326636142430383125) := rfl
  have hInt19 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (75509346037768680359584819768564326636142430383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24924958632446279273642985067308897253726756313938737765788133671857453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (614032850499760945009 : Int) * (10802680066450351339412216486528045789064679301903 : Int) * (24924958632446279273642985067308897253726756313938737765788133671857453125 : Int) = (6633200434239456215079715115604520778696429747008496719692565692052127 : Int) * 330091040915374585018225 * 75509346037768680359584819768564326636142430383125 := rfl
  have hBridge23 : ((q11EdgeS000G007082F03LogY ^ 2) * q11EdgeS000G007082F03LogH3) = N3.frac (6633200434239456215079715115604520778696429747008496719692565692052127) (24924958632446279273642985067308897253726756313938737765788133671857453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24924958632446279273642985067308897253726756313938737765788133671857453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24924958632446279273642985067308897253726756313938737765788133671857453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24924958632446279273642985067308897253726756313938737765788133671857453125 + (6633200434239456215079715115604520778696429747008496719692565692052127 : Int) * 5) * (24924958632446279273642985067308897253726756313938737765788133671857453125 : Int) = (4991624926923495310943676728577383971524047692534756049877319300063542752 : Int) * 5 * 24924958632446279273642985067308897253726756313938737765788133671857453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082F03LogY ^ 2) * q11EdgeS000G007082F03LogH3)) = N3.frac (4991624926923495310943676728577383971524047692534756049877319300063542752) (24924958632446279273642985067308897253726756313938737765788133671857453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24924958632446279273642985067308897253726756313938737765788133671857453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24924958632446279273642985067308897253726756313938737765788133671857453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4991624926923495310943676728577383971524047692534756049877319300063542752 : Int) * 24924958632446279273642985067308897253726756313938737765788133671857453125 = (4991624926923495310943676728577383971524047692534756049877319300063542752 : Int) * 24924958632446279273642985067308897253726756313938737765788133671857453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082F03LogY ^ 2) * q11EdgeS000G007082F03LogH3)) = q11EdgeS000G007082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F03LogY ^ 2) 2 3 q11EdgeS000G007082F03LogH3 q11EdgeS000G007082F03LogH2 q11EdgeS000G007082F03LogH3_exact hBridge32
theorem q11EdgeS000G007082F03LogH1_exact : hsum (q11EdgeS000G007082F03LogY ^ 2) 1 5 = q11EdgeS000G007082F03LogH1 := by
  have hBridge1 : q11EdgeS000G007082F03LogY = N3.frac (24779686247) (574535500135) := rfl
  have hInt2 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24779686247 : Int) * (24779686247 : Int) * (330091040915374585018225 : Int) = (614032850499760945009 : Int) * 574535500135 * 574535500135 := rfl
  have hBridge6 : (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) = N3.frac (614032850499760945009) (330091040915374585018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F03LogY ^ 2) = (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) := pow_two q11EdgeS000G007082F03LogY
  have hBridge8 : (q11EdgeS000G007082F03LogY ^ 2) = N3.frac (614032850499760945009) (330091040915374585018225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F03LogH1 = N3.frac (2745566868268119072861415257112718382922703118452669734973235333080281653824033150300631395259143) (8227505539756843734339195325553846229647031160784078362113253395006118987365031069623430208203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F03LogH2 = N3.frac (4991624926923495310943676728577383971524047692534756049877319300063542752) (24924958632446279273642985067308897253726756313938737765788133671857453125) := rfl
  have hInt19 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24924958632446279273642985067308897253726756313938737765788133671857453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8227505539756843734339195325553846229647031160784078362113253395006118987365031069623430208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (614032850499760945009 : Int) * (4991624926923495310943676728577383971524047692534756049877319300063542752 : Int) * (8227505539756843734339195325553846229647031160784078362113253395006118987365031069623430208203125 : Int) = (3065021682504494748350148594769639707026064857976947602150868078241991369022793759487992524768 : Int) * 330091040915374585018225 * 24924958632446279273642985067308897253726756313938737765788133671857453125 := rfl
  have hBridge23 : ((q11EdgeS000G007082F03LogY ^ 2) * q11EdgeS000G007082F03LogH2) = N3.frac (3065021682504494748350148594769639707026064857976947602150868078241991369022793759487992524768) (8227505539756843734339195325553846229647031160784078362113253395006118987365031069623430208203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8227505539756843734339195325553846229647031160784078362113253395006118987365031069623430208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8227505539756843734339195325553846229647031160784078362113253395006118987365031069623430208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8227505539756843734339195325553846229647031160784078362113253395006118987365031069623430208203125 + (3065021682504494748350148594769639707026064857976947602150868078241991369022793759487992524768 : Int) * 3) * (8227505539756843734339195325553846229647031160784078362113253395006118987365031069623430208203125 : Int) = (2745566868268119072861415257112718382922703118452669734973235333080281653824033150300631395259143 : Int) * 3 * 8227505539756843734339195325553846229647031160784078362113253395006118987365031069623430208203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082F03LogY ^ 2) * q11EdgeS000G007082F03LogH2)) = N3.frac (2745566868268119072861415257112718382922703118452669734973235333080281653824033150300631395259143) (8227505539756843734339195325553846229647031160784078362113253395006118987365031069623430208203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8227505539756843734339195325553846229647031160784078362113253395006118987365031069623430208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8227505539756843734339195325553846229647031160784078362113253395006118987365031069623430208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2745566868268119072861415257112718382922703118452669734973235333080281653824033150300631395259143 : Int) * 8227505539756843734339195325553846229647031160784078362113253395006118987365031069623430208203125 = (2745566868268119072861415257112718382922703118452669734973235333080281653824033150300631395259143 : Int) * 8227505539756843734339195325553846229647031160784078362113253395006118987365031069623430208203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082F03LogY ^ 2) * q11EdgeS000G007082F03LogH2)) = q11EdgeS000G007082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F03LogY ^ 2) 1 4 q11EdgeS000G007082F03LogH2 q11EdgeS000G007082F03LogH1 q11EdgeS000G007082F03LogH2_exact hBridge32
theorem q11EdgeS000G007082F03LogH0_exact : hsum (q11EdgeS000G007082F03LogY ^ 2) 0 6 = q11EdgeS000G007082F03LogH0 := by
  have hBridge1 : q11EdgeS000G007082F03LogY = N3.frac (24779686247) (574535500135) := rfl
  have hInt2 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24779686247 : Int) * (24779686247 : Int) * (330091040915374585018225 : Int) = (614032850499760945009 : Int) * 574535500135 * 574535500135 := rfl
  have hBridge6 : (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) = N3.frac (614032850499760945009) (330091040915374585018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F03LogY ^ 2) = (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) := pow_two q11EdgeS000G007082F03LogY
  have hBridge8 : (q11EdgeS000G007082F03LogY ^ 2) = N3.frac (614032850499760945009) (330091040915374585018225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F03LogH0 = N3.frac (2717511736005707739386696348736265888419892312774218051636924577031170682796233883960135122464787721797677791630754420412) (2715825867755347364575576820467867325365391071200808334811571559173289500506151249048182563206567286854286158122626953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F03LogH1 = N3.frac (2745566868268119072861415257112718382922703118452669734973235333080281653824033150300631395259143) (8227505539756843734339195325553846229647031160784078362113253395006118987365031069623430208203125) := rfl
  have hInt19 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8227505539756843734339195325553846229647031160784078362113253395006118987365031069623430208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2715825867755347364575576820467867325365391071200808334811571559173289500506151249048182563206567286854286158122626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (614032850499760945009 : Int) * (2745566868268119072861415257112718382922703118452669734973235333080281653824033150300631395259143 : Int) * (2715825867755347364575576820467867325365391071200808334811571559173289500506151249048182563206567286854286158122626953125 : Int) = (1685868250360374811119528268398563054501241573409716825353017857881182290082634911952559258220434943391633508127467287 : Int) * 330091040915374585018225 * 8227505539756843734339195325553846229647031160784078362113253395006118987365031069623430208203125 := rfl
  have hBridge23 : ((q11EdgeS000G007082F03LogY ^ 2) * q11EdgeS000G007082F03LogH1) = N3.frac (1685868250360374811119528268398563054501241573409716825353017857881182290082634911952559258220434943391633508127467287) (2715825867755347364575576820467867325365391071200808334811571559173289500506151249048182563206567286854286158122626953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2715825867755347364575576820467867325365391071200808334811571559173289500506151249048182563206567286854286158122626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2715825867755347364575576820467867325365391071200808334811571559173289500506151249048182563206567286854286158122626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2715825867755347364575576820467867325365391071200808334811571559173289500506151249048182563206567286854286158122626953125 + (1685868250360374811119528268398563054501241573409716825353017857881182290082634911952559258220434943391633508127467287 : Int) * 1) * (2715825867755347364575576820467867325365391071200808334811571559173289500506151249048182563206567286854286158122626953125 : Int) = (2717511736005707739386696348736265888419892312774218051636924577031170682796233883960135122464787721797677791630754420412 : Int) * 1 * 2715825867755347364575576820467867325365391071200808334811571559173289500506151249048182563206567286854286158122626953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082F03LogY ^ 2) * q11EdgeS000G007082F03LogH1)) = N3.frac (2717511736005707739386696348736265888419892312774218051636924577031170682796233883960135122464787721797677791630754420412) (2715825867755347364575576820467867325365391071200808334811571559173289500506151249048182563206567286854286158122626953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2715825867755347364575576820467867325365391071200808334811571559173289500506151249048182563206567286854286158122626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2715825867755347364575576820467867325365391071200808334811571559173289500506151249048182563206567286854286158122626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2717511736005707739386696348736265888419892312774218051636924577031170682796233883960135122464787721797677791630754420412 : Int) * 2715825867755347364575576820467867325365391071200808334811571559173289500506151249048182563206567286854286158122626953125 = (2717511736005707739386696348736265888419892312774218051636924577031170682796233883960135122464787721797677791630754420412 : Int) * 2715825867755347364575576820467867325365391071200808334811571559173289500506151249048182563206567286854286158122626953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082F03LogY ^ 2) * q11EdgeS000G007082F03LogH1)) = q11EdgeS000G007082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F03LogY ^ 2) 0 5 q11EdgeS000G007082F03LogH1 q11EdgeS000G007082F03LogH0 q11EdgeS000G007082F03LogH1_exact hBridge32
theorem q11EdgeS000G007082F03LogP0_exact : (q11EdgeS000G007082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G007082F03LogP0 := by
  have hBridge1 : q11EdgeS000G007082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G007082F03LogP1_exact : (q11EdgeS000G007082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G007082F03LogP1 := by
  have hBridge1 : q11EdgeS000G007082F03LogP1 = N3.frac (614032850499760945009) (330091040915374585018225) := rfl
  have hBridge2 : q11EdgeS000G007082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082F03LogY = N3.frac (24779686247) (574535500135) := rfl
  have hInt4 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24779686247 : Int) * (24779686247 : Int) * (330091040915374585018225 : Int) = (614032850499760945009 : Int) * 574535500135 * 574535500135 := rfl
  have hBridge8 : (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) = N3.frac (614032850499760945009) (330091040915374585018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F03LogY ^ 2) = (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) := pow_two q11EdgeS000G007082F03LogY
  have hBridge10 : (q11EdgeS000G007082F03LogY ^ 2) = N3.frac (614032850499760945009) (330091040915374585018225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (614032850499760945009 : Int) * (330091040915374585018225 : Int) = (614032850499760945009 : Int) * 1 * 330091040915374585018225 := rfl
  have hBridge15 : (q11EdgeS000G007082F03LogP0 * (q11EdgeS000G007082F03LogY ^ 2)) = N3.frac (614032850499760945009) (330091040915374585018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (614032850499760945009 : Int) * 330091040915374585018225 = (614032850499760945009 : Int) * 330091040915374585018225 := rfl
  have hBridge19 : (q11EdgeS000G007082F03LogP0 * (q11EdgeS000G007082F03LogY ^ 2)) = q11EdgeS000G007082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F03LogY ^ 2) 0 q11EdgeS000G007082F03LogP0 q11EdgeS000G007082F03LogP1 q11EdgeS000G007082F03LogP0_exact hBridge19
theorem q11EdgeS000G007082F03LogP2_exact : (q11EdgeS000G007082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G007082F03LogP2 := by
  have hBridge1 : q11EdgeS000G007082F03LogP2 = N3.frac (377036341492861775014900093456288722010081) (108960095292595498354379249305287628623582150625) := rfl
  have hBridge2 : q11EdgeS000G007082F03LogP1 = N3.frac (614032850499760945009) (330091040915374585018225) := rfl
  have hBridge3 : q11EdgeS000G007082F03LogY = N3.frac (24779686247) (574535500135) := rfl
  have hInt4 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24779686247 : Int) * (24779686247 : Int) * (330091040915374585018225 : Int) = (614032850499760945009 : Int) * 574535500135 * 574535500135 := rfl
  have hBridge8 : (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) = N3.frac (614032850499760945009) (330091040915374585018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F03LogY ^ 2) = (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) := pow_two q11EdgeS000G007082F03LogY
  have hBridge10 : (q11EdgeS000G007082F03LogY ^ 2) = N3.frac (614032850499760945009) (330091040915374585018225) := hBridge9.trans hBridge8
  have hInt11 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108960095292595498354379249305287628623582150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (614032850499760945009 : Int) * (614032850499760945009 : Int) * (108960095292595498354379249305287628623582150625 : Int) = (377036341492861775014900093456288722010081 : Int) * 330091040915374585018225 * 330091040915374585018225 := rfl
  have hBridge15 : (q11EdgeS000G007082F03LogP1 * (q11EdgeS000G007082F03LogY ^ 2)) = N3.frac (377036341492861775014900093456288722010081) (108960095292595498354379249305287628623582150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108960095292595498354379249305287628623582150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108960095292595498354379249305287628623582150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (377036341492861775014900093456288722010081 : Int) * 108960095292595498354379249305287628623582150625 = (377036341492861775014900093456288722010081 : Int) * 108960095292595498354379249305287628623582150625 := rfl
  have hBridge19 : (q11EdgeS000G007082F03LogP1 * (q11EdgeS000G007082F03LogY ^ 2)) = q11EdgeS000G007082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F03LogY ^ 2) 1 q11EdgeS000G007082F03LogP1 q11EdgeS000G007082F03LogP2 q11EdgeS000G007082F03LogP1_exact hBridge19
theorem q11EdgeS000G007082F03LogP3_exact : (q11EdgeS000G007082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G007082F03LogP3 := by
  have hBridge1 : q11EdgeS000G007082F03LogP3 = N3.frac (231512699508863208695666535359490930160145033906556978584635729) (35966751273371254363121190573317312054439763800777399373431650320140625) := rfl
  have hBridge2 : q11EdgeS000G007082F03LogP2 = N3.frac (377036341492861775014900093456288722010081) (108960095292595498354379249305287628623582150625) := rfl
  have hBridge3 : q11EdgeS000G007082F03LogY = N3.frac (24779686247) (574535500135) := rfl
  have hInt4 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24779686247 : Int) * (24779686247 : Int) * (330091040915374585018225 : Int) = (614032850499760945009 : Int) * 574535500135 * 574535500135 := rfl
  have hBridge8 : (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) = N3.frac (614032850499760945009) (330091040915374585018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F03LogY ^ 2) = (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) := pow_two q11EdgeS000G007082F03LogY
  have hBridge10 : (q11EdgeS000G007082F03LogY ^ 2) = N3.frac (614032850499760945009) (330091040915374585018225) := hBridge9.trans hBridge8
  have hInt11 : (108960095292595498354379249305287628623582150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35966751273371254363121190573317312054439763800777399373431650320140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (377036341492861775014900093456288722010081 : Int) * (614032850499760945009 : Int) * (35966751273371254363121190573317312054439763800777399373431650320140625 : Int) = (231512699508863208695666535359490930160145033906556978584635729 : Int) * 108960095292595498354379249305287628623582150625 * 330091040915374585018225 := rfl
  have hBridge15 : (q11EdgeS000G007082F03LogP2 * (q11EdgeS000G007082F03LogY ^ 2)) = N3.frac (231512699508863208695666535359490930160145033906556978584635729) (35966751273371254363121190573317312054439763800777399373431650320140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35966751273371254363121190573317312054439763800777399373431650320140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35966751273371254363121190573317312054439763800777399373431650320140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (231512699508863208695666535359490930160145033906556978584635729 : Int) * 35966751273371254363121190573317312054439763800777399373431650320140625 = (231512699508863208695666535359490930160145033906556978584635729 : Int) * 35966751273371254363121190573317312054439763800777399373431650320140625 := rfl
  have hBridge19 : (q11EdgeS000G007082F03LogP2 * (q11EdgeS000G007082F03LogY ^ 2)) = q11EdgeS000G007082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F03LogY ^ 2) 2 q11EdgeS000G007082F03LogP2 q11EdgeS000G007082F03LogP3 q11EdgeS000G007082F03LogP2_exact hBridge19
theorem q11EdgeS000G007082F03LogP4_exact : (q11EdgeS000G007082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G007082F03LogP4 := by
  have hBridge1 : q11EdgeS000G007082F03LogP4 = N3.frac (142156402806321881783679032705472284389780912376988317101352105508658977213065626561) (11872302366171491680143138997913198022578688543699968776498201147194976893744633578100187890625) := rfl
  have hBridge2 : q11EdgeS000G007082F03LogP3 = N3.frac (231512699508863208695666535359490930160145033906556978584635729) (35966751273371254363121190573317312054439763800777399373431650320140625) := rfl
  have hBridge3 : q11EdgeS000G007082F03LogY = N3.frac (24779686247) (574535500135) := rfl
  have hInt4 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24779686247 : Int) * (24779686247 : Int) * (330091040915374585018225 : Int) = (614032850499760945009 : Int) * 574535500135 * 574535500135 := rfl
  have hBridge8 : (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) = N3.frac (614032850499760945009) (330091040915374585018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F03LogY ^ 2) = (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) := pow_two q11EdgeS000G007082F03LogY
  have hBridge10 : (q11EdgeS000G007082F03LogY ^ 2) = N3.frac (614032850499760945009) (330091040915374585018225) := hBridge9.trans hBridge8
  have hInt11 : (35966751273371254363121190573317312054439763800777399373431650320140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11872302366171491680143138997913198022578688543699968776498201147194976893744633578100187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231512699508863208695666535359490930160145033906556978584635729 : Int) * (614032850499760945009 : Int) * (11872302366171491680143138997913198022578688543699968776498201147194976893744633578100187890625 : Int) = (142156402806321881783679032705472284389780912376988317101352105508658977213065626561 : Int) * 35966751273371254363121190573317312054439763800777399373431650320140625 * 330091040915374585018225 := rfl
  have hBridge15 : (q11EdgeS000G007082F03LogP3 * (q11EdgeS000G007082F03LogY ^ 2)) = N3.frac (142156402806321881783679032705472284389780912376988317101352105508658977213065626561) (11872302366171491680143138997913198022578688543699968776498201147194976893744633578100187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11872302366171491680143138997913198022578688543699968776498201147194976893744633578100187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11872302366171491680143138997913198022578688543699968776498201147194976893744633578100187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (142156402806321881783679032705472284389780912376988317101352105508658977213065626561 : Int) * 11872302366171491680143138997913198022578688543699968776498201147194976893744633578100187890625 = (142156402806321881783679032705472284389780912376988317101352105508658977213065626561 : Int) * 11872302366171491680143138997913198022578688543699968776498201147194976893744633578100187890625 := rfl
  have hBridge19 : (q11EdgeS000G007082F03LogP3 * (q11EdgeS000G007082F03LogY ^ 2)) = q11EdgeS000G007082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F03LogY ^ 2) 3 q11EdgeS000G007082F03LogP3 q11EdgeS000G007082F03LogP4 q11EdgeS000G007082F03LogP3_exact hBridge19
theorem q11EdgeS000G007082F03LogP5_exact : (q11EdgeS000G007082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G007082F03LogP5 := by
  have hBridge1 : q11EdgeS000G007082F03LogP5 = N3.frac (87288701231958041294563003177030973277493531314737318438440878018906855336883028998599603522060050784049) (3918940646111612358694916046851179401681660997403763830896928656815713564943941196317723756430833025763760689931640625) := rfl
  have hBridge2 : q11EdgeS000G007082F03LogP4 = N3.frac (142156402806321881783679032705472284389780912376988317101352105508658977213065626561) (11872302366171491680143138997913198022578688543699968776498201147194976893744633578100187890625) := rfl
  have hBridge3 : q11EdgeS000G007082F03LogY = N3.frac (24779686247) (574535500135) := rfl
  have hInt4 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24779686247 : Int) * (24779686247 : Int) * (330091040915374585018225 : Int) = (614032850499760945009 : Int) * 574535500135 * 574535500135 := rfl
  have hBridge8 : (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) = N3.frac (614032850499760945009) (330091040915374585018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F03LogY ^ 2) = (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) := pow_two q11EdgeS000G007082F03LogY
  have hBridge10 : (q11EdgeS000G007082F03LogY ^ 2) = N3.frac (614032850499760945009) (330091040915374585018225) := hBridge9.trans hBridge8
  have hInt11 : (11872302366171491680143138997913198022578688543699968776498201147194976893744633578100187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3918940646111612358694916046851179401681660997403763830896928656815713564943941196317723756430833025763760689931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (142156402806321881783679032705472284389780912376988317101352105508658977213065626561 : Int) * (614032850499760945009 : Int) * (3918940646111612358694916046851179401681660997403763830896928656815713564943941196317723756430833025763760689931640625 : Int) = (87288701231958041294563003177030973277493531314737318438440878018906855336883028998599603522060050784049 : Int) * 11872302366171491680143138997913198022578688543699968776498201147194976893744633578100187890625 * 330091040915374585018225 := rfl
  have hBridge15 : (q11EdgeS000G007082F03LogP4 * (q11EdgeS000G007082F03LogY ^ 2)) = N3.frac (87288701231958041294563003177030973277493531314737318438440878018906855336883028998599603522060050784049) (3918940646111612358694916046851179401681660997403763830896928656815713564943941196317723756430833025763760689931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3918940646111612358694916046851179401681660997403763830896928656815713564943941196317723756430833025763760689931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3918940646111612358694916046851179401681660997403763830896928656815713564943941196317723756430833025763760689931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87288701231958041294563003177030973277493531314737318438440878018906855336883028998599603522060050784049 : Int) * 3918940646111612358694916046851179401681660997403763830896928656815713564943941196317723756430833025763760689931640625 = (87288701231958041294563003177030973277493531314737318438440878018906855336883028998599603522060050784049 : Int) * 3918940646111612358694916046851179401681660997403763830896928656815713564943941196317723756430833025763760689931640625 := rfl
  have hBridge19 : (q11EdgeS000G007082F03LogP4 * (q11EdgeS000G007082F03LogY ^ 2)) = q11EdgeS000G007082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F03LogY ^ 2) 4 q11EdgeS000G007082F03LogP4 q11EdgeS000G007082F03LogP5 q11EdgeS000G007082F03LogP4_exact hBridge19
theorem q11EdgeS000G007082F03LogP6_exact : (q11EdgeS000G007082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G007082F03LogP6 := by
  have hBridge1 : q11EdgeS000G007082F03LogP6 = N3.frac (53598130033881190992809823574158835261295262417775595842851058357845503658348582204951878184355059647871797767932859623361441) (1293607197160552747203929600414408587161130974089207185059955978957071821819840841951258705757803601531111938074401464292533754052519775390625) := rfl
  have hBridge2 : q11EdgeS000G007082F03LogP5 = N3.frac (87288701231958041294563003177030973277493531314737318438440878018906855336883028998599603522060050784049) (3918940646111612358694916046851179401681660997403763830896928656815713564943941196317723756430833025763760689931640625) := rfl
  have hBridge3 : q11EdgeS000G007082F03LogY = N3.frac (24779686247) (574535500135) := rfl
  have hInt4 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24779686247 : Int) * (24779686247 : Int) * (330091040915374585018225 : Int) = (614032850499760945009 : Int) * 574535500135 * 574535500135 := rfl
  have hBridge8 : (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) = N3.frac (614032850499760945009) (330091040915374585018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F03LogY ^ 2) = (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) := pow_two q11EdgeS000G007082F03LogY
  have hBridge10 : (q11EdgeS000G007082F03LogY ^ 2) = N3.frac (614032850499760945009) (330091040915374585018225) := hBridge9.trans hBridge8
  have hInt11 : (3918940646111612358694916046851179401681660997403763830896928656815713564943941196317723756430833025763760689931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1293607197160552747203929600414408587161130974089207185059955978957071821819840841951258705757803601531111938074401464292533754052519775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87288701231958041294563003177030973277493531314737318438440878018906855336883028998599603522060050784049 : Int) * (614032850499760945009 : Int) * (1293607197160552747203929600414408587161130974089207185059955978957071821819840841951258705757803601531111938074401464292533754052519775390625 : Int) = (53598130033881190992809823574158835261295262417775595842851058357845503658348582204951878184355059647871797767932859623361441 : Int) * 3918940646111612358694916046851179401681660997403763830896928656815713564943941196317723756430833025763760689931640625 * 330091040915374585018225 := rfl
  have hBridge15 : (q11EdgeS000G007082F03LogP5 * (q11EdgeS000G007082F03LogY ^ 2)) = N3.frac (53598130033881190992809823574158835261295262417775595842851058357845503658348582204951878184355059647871797767932859623361441) (1293607197160552747203929600414408587161130974089207185059955978957071821819840841951258705757803601531111938074401464292533754052519775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1293607197160552747203929600414408587161130974089207185059955978957071821819840841951258705757803601531111938074401464292533754052519775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1293607197160552747203929600414408587161130974089207185059955978957071821819840841951258705757803601531111938074401464292533754052519775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53598130033881190992809823574158835261295262417775595842851058357845503658348582204951878184355059647871797767932859623361441 : Int) * 1293607197160552747203929600414408587161130974089207185059955978957071821819840841951258705757803601531111938074401464292533754052519775390625 = (53598130033881190992809823574158835261295262417775595842851058357845503658348582204951878184355059647871797767932859623361441 : Int) * 1293607197160552747203929600414408587161130974089207185059955978957071821819840841951258705757803601531111938074401464292533754052519775390625 := rfl
  have hBridge19 : (q11EdgeS000G007082F03LogP5 * (q11EdgeS000G007082F03LogY ^ 2)) = q11EdgeS000G007082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F03LogY ^ 2) 5 q11EdgeS000G007082F03LogP5 q11EdgeS000G007082F03LogP6 q11EdgeS000G007082F03LogP5_exact hBridge19
def q11EdgeS000G007082F03LogPositive : QI := ⟨((1952759778769 : Rat) / 549755813888), ((976379889385 : Rat) / 274877906944)⟩
theorem q11EdgeS000G007082F03LogPositive_exact : logPos q11EdgeS000G007082F03LogArgument q11EdgeS000G007082F03LogK = q11EdgeS000G007082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G007082F03LogArgument q11EdgeS000G007082F03LogK q11EdgeS000G007082F03LogDown q11EdgeS000G007082F03LogUp q11EdgeS000G007082F03LogY q11EdgeS000G007082F03LogH0 q11EdgeS000G007082F03LogP6 q11EdgeS000G007082F03LogPositive
    q11EdgeS000G007082F03LogDown_exact q11EdgeS000G007082F03LogUp_exact q11EdgeS000G007082F03LogY_exact q11EdgeS000G007082F03LogH0_exact q11EdgeS000G007082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F03LogDown = N3.frac (299657593191) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G007082F03LogUp = N3.frac (1198630372765) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G007082F03LogY = N3.frac (24779686247) (574535500135) := rfl
  have hBridge7 : q11EdgeS000G007082F03LogH0 = N3.frac (2717511736005707739386696348736265888419892312774218051636924577031170682796233883960135122464787721797677791630754420412) (2715825867755347364575576820467867325365391071200808334811571559173289500506151249048182563206567286854286158122626953125) := rfl
  have hBridge8 : q11EdgeS000G007082F03LogP6 = N3.frac (53598130033881190992809823574158835261295262417775595842851058357845503658348582204951878184355059647871797767932859623361441) (1293607197160552747203929600414408587161130974089207185059955978957071821819840841951258705757803601531111938074401464292533754052519775390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (299657593191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299657593190 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G007082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (574535500135 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574535500134 rfl
  have hInt15 : (0 : Int) * 574535500135 ≤ (24779686247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24779686247 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G007082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2715825867755347364575576820467867325365391071200808334811571559173289500506151249048182563206567286854286158122626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1560338373210388867927083210553619258475629730712219811657242796734967630306445943515852511664671385469357308725391169173703076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24779686247 : Int) * (2717511736005707739386696348736265888419892312774218051636924577031170682796233883960135122464787721797677791630754420412 : Int) * (1560338373210388867927083210553619258475629730712219811657242796734967630306445943515852511664671385469357308725391169173703076171875 : Int) = (67339088190761730783181979727545163665413642104072313470326635778835592258795436277762354190402361051604378489809937013717692473764 : Int) * 574535500135 * 2715825867755347364575576820467867325365391071200808334811571559173289500506151249048182563206567286854286158122626953125 := rfl
  have hBridge21 : (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogH0) = N3.frac (67339088190761730783181979727545163665413642104072313470326635778835592258795436277762354190402361051604378489809937013717692473764) (1560338373210388867927083210553619258475629730712219811657242796734967630306445943515852511664671385469357308725391169173703076171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1560338373210388867927083210553619258475629730712219811657242796734967630306445943515852511664671385469357308725391169173703076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1560338373210388867927083210553619258475629730712219811657242796734967630306445943515852511664671385469357308725391169173703076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (67339088190761730783181979727545163665413642104072313470326635778835592258795436277762354190402361051604378489809937013717692473764 : Int) * (1560338373210388867927083210553619258475629730712219811657242796734967630306445943515852511664671385469357308725391169173703076171875 : Int) = (134678176381523461566363959455090327330827284208144626940653271557671184517590872555524708380804722103208756979619874027435384947528 : Int) * 1 * 1560338373210388867927083210553619258475629730712219811657242796734967630306445943515852511664671385469357308725391169173703076171875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogH0)) = N3.frac (134678176381523461566363959455090327330827284208144626940653271557671184517590872555524708380804722103208756979619874027435384947528) (1560338373210388867927083210553619258475629730712219811657242796734967630306445943515852511664671385469357308725391169173703076171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1293607197160552747203929600414408587161130974089207185059955978957071821819840841951258705757803601531111938074401464292533754052519775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (743223257998873724507857915811422940884859124030582376174057308331184794844377863996565909805332496384781649104245394128087224330933532211030599365234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24779686247 : Int) * (53598130033881190992809823574158835261295262417775595842851058357845503658348582204951878184355059647871797767932859623361441 : Int) * (743223257998873724507857915811422940884859124030582376174057308331184794844377863996565909805332496384781649104245394128087224330933532211030599365234375 : Int) = (1328144845665483392476509861107080074717856865540009900639326744059298631553568549195994991141682402121233449969211179228391099457801927 : Int) * 574535500135 * 1293607197160552747203929600414408587161130974089207185059955978957071821819840841951258705757803601531111938074401464292533754052519775390625 := rfl
  have hBridge31 : (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogP6) = N3.frac (1328144845665483392476509861107080074717856865540009900639326744059298631553568549195994991141682402121233449969211179228391099457801927) (743223257998873724507857915811422940884859124030582376174057308331184794844377863996565909805332496384781649104245394128087224330933532211030599365234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (574535500135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (24779686247 : Int) * (24779686247 : Int) * (330091040915374585018225 : Int) = (614032850499760945009 : Int) * 574535500135 * 574535500135 := rfl
  have hBridge36 : (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) = N3.frac (614032850499760945009) (330091040915374585018225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G007082F03LogY ^ 2) = (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogY) := pow_two q11EdgeS000G007082F03LogY
  have hBridge38 : (q11EdgeS000G007082F03LogY ^ 2) = N3.frac (614032850499760945009) (330091040915374585018225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 330091040915374585018225 - (614032850499760945009 : Int) * 1) * (330091040915374585018225 : Int) = (329477008064874824073216 : Int) * 1 * 330091040915374585018225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G007082F03LogY ^ 2)) = N3.frac (329477008064874824073216) (330091040915374585018225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (743223257998873724507857915811422940884859124030582376174057308331184794844377863996565909805332496384781649104245394128087224330933532211030599365234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (330091040915374585018225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (741840719731851307615922893927187729186002079208396345282577546164779169269788486076356742834318393206809065520888122661141995619685311814041600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (329477008064874824073216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1328144845665483392476509861107080074717856865540009900639326744059298631553568549195994991141682402121233449969211179228391099457801927 : Int) * 330091040915374585018225 * (741840719731851307615922893927187729186002079208396345282577546164779169269788486076356742834318393206809065520888122661141995619685311814041600000000000 : Int) = (1328144845665483392476509861107080074717856865540009900639326744059298631553568549195994991141682402121233449969211179228391099457801927 : Int) * 743223257998873724507857915811422940884859124030582376174057308331184794844377863996565909805332496384781649104245394128087224330933532211030599365234375 * (329477008064874824073216 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogP6) / ((1 : Rat) - (q11EdgeS000G007082F03LogY ^ 2))) = N3.frac (1328144845665483392476509861107080074717856865540009900639326744059298631553568549195994991141682402121233449969211179228391099457801927) (741840719731851307615922893927187729186002079208396345282577546164779169269788486076356742834318393206809065520888122661141995619685311814041600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (741840719731851307615922893927187729186002079208396345282577546164779169269788486076356742834318393206809065520888122661141995619685311814041600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (370920359865925653807961446963593864593001039604198172641288773082389584634894243038178371417159196603404532760444061330570997809842655907020800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1328144845665483392476509861107080074717856865540009900639326744059298631553568549195994991141682402121233449969211179228391099457801927 : Int) * (370920359865925653807961446963593864593001039604198172641288773082389584634894243038178371417159196603404532760444061330570997809842655907020800000000000 : Int) = (1328144845665483392476509861107080074717856865540009900639326744059298631553568549195994991141682402121233449969211179228391099457801927 : Int) * 1 * 741840719731851307615922893927187729186002079208396345282577546164779169269788486076356742834318393206809065520888122661141995619685311814041600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogP6) / ((1 : Rat) - (q11EdgeS000G007082F03LogY ^ 2)))) = N3.frac (1328144845665483392476509861107080074717856865540009900639326744059298631553568549195994991141682402121233449969211179228391099457801927) (370920359865925653807961446963593864593001039604198172641288773082389584634894243038178371417159196603404532760444061330570997809842655907020800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G007082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G007082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G007082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G007082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1198630372765 : Int) * 274877906944 - (299657593191 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G007082F03LogUp - q11EdgeS000G007082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198630372764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (299657593191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1198630372764 : Int) = (1 : Int) * 1099511627776 * (299657593191 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G007082F03LogUp - q11EdgeS000G007082F03LogDown) / q11EdgeS000G007082F03LogDown) = N3.frac (1) (1198630372764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1560338373210388867927083210553619258475629730712219811657242796734967630306445943515852511664671385469357308725391169173703076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (370920359865925653807961446963593864593001039604198172641288773082389584634894243038178371417159196603404532760444061330570997809842655907020800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7789327557184438729967190386235471156453021831688161625467064234730181277332779103801745799760343128671495187969325287941990954006695774047436800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((134678176381523461566363959455090327330827284208144626940653271557671184517590872555524708380804722103208756979619874027435384947528 : Int) * 370920359865925653807961446963593864593001039604198172641288773082389584634894243038178371417159196603404532760444061330570997809842655907020800000000000 - (1328144845665483392476509861107080074717856865540009900639326744059298631553568549195994991141682402121233449969211179228391099457801927 : Int) * 1560338373210388867927083210553619258475629730712219811657242796734967630306445943515852511664671385469357308725391169173703076171875) * (7789327557184438729967190386235471156453021831688161625467064234730181277332779103801745799760343128671495187969325287941990954006695774047436800000000000 : Int) = (672323675845724814502010961982950566634756921460694857575579247267929325454240767686854206982122489304075137883273336510407608393408462004693538346617261 : Int) * 1560338373210388867927083210553619258475629730712219811657242796734967630306445943515852511664671385469357308725391169173703076171875 * 370920359865925653807961446963593864593001039604198172641288773082389584634894243038178371417159196603404532760444061330570997809842655907020800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogP6) / ((1 : Rat) - (q11EdgeS000G007082F03LogY ^ 2))))) = N3.frac (672323675845724814502010961982950566634756921460694857575579247267929325454240767686854206982122489304075137883273336510407608393408462004693538346617261) (7789327557184438729967190386235471156453021831688161625467064234730181277332779103801745799760343128671495187969325287941990954006695774047436800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G007082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7789327557184438729967190386235471156453021831688161625467064234730181277332779103801745799760343128671495187969325287941990954006695774047436800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (15213530385125856894467168723116154602447308265015940674740359833457385307290584187112784765156920173186514039002588453011701082044327683686400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((672323675845724814502010961982950566634756921460694857575579247267929325454240767686854206982122489304075137883273336510407608393408462004693538346617261 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 7789327557184438729967190386235471156453021831688161625467064234730181277332779103801745799760343128671495187969325287941990954006695774047436800000000000) * (15213530385125856894467168723116154602447308265015940674740359833457385307290584187112784765156920173186514039002588453011701082044327683686400000000000000000000 : Int) = (54039210643451414429862763741482174731176473671153212571885853158825488558803394372510561575507143810580317589171998382004599407180989386602841727600837593864769 : Int) * 7789327557184438729967190386235471156453021831688161625467064234730181277332779103801745799760343128671495187969325287941990954006695774047436800000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogP6) / ((1 : Rat) - (q11EdgeS000G007082F03LogY ^ 2))))) + ((q11EdgeS000G007082F03LogK : Rat) * L2.lo)) = N3.frac (54039210643451414429862763741482174731176473671153212571885853158825488558803394372510561575507143810580317589171998382004599407180989386602841727600837593864769) (15213530385125856894467168723116154602447308265015940674740359833457385307290584187112784765156920173186514039002588453011701082044327683686400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1560338373210388867927083210553619258475629730712219811657242796734967630306445943515852511664671385469357308725391169173703076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (370920359865925653807961446963593864593001039604198172641288773082389584634894243038178371417159196603404532760444061330570997809842655907020800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1557865511436887745993438077247094231290604366337632325093412846946036255466555820760349159952068625734299037593865057588398190801339154809487360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((134678176381523461566363959455090327330827284208144626940653271557671184517590872555524708380804722103208756979619874027435384947528 : Int) * 370920359865925653807961446963593864593001039604198172641288773082389584634894243038178371417159196603404532760444061330570997809842655907020800000000000 + (1328144845665483392476509861107080074717856865540009900639326744059298631553568549195994991141682402121233449969211179228391099457801927 : Int) * 1560338373210388867927083210553619258475629730712219811657242796734967630306445943515852511664671385469357308725391169173703076171875) * (1557865511436887745993438077247094231290604366337632325093412846946036255466555820760349159952068625734299037593865057588398190801339154809487360000000000 : Int) = (134464735169144974056818895986650610129634217591611599145113519989669030461192803635479346446400311107172953166786845120442501420055597919423943114859639 : Int) * 1560338373210388867927083210553619258475629730712219811657242796734967630306445943515852511664671385469357308725391169173703076171875 * 370920359865925653807961446963593864593001039604198172641288773082389584634894243038178371417159196603404532760444061330570997809842655907020800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogP6) / ((1 : Rat) - (q11EdgeS000G007082F03LogY ^ 2))))) = N3.frac (134464735169144974056818895986650610129634217591611599145113519989669030461192803635479346446400311107172953166786845120442501420055597919423943114859639) (1557865511436887745993438077247094231290604366337632325093412846946036255466555820760349159952068625734299037593865057588398190801339154809487360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1557865511436887745993438077247094231290604366337632325093412846946036255466555820760349159952068625734299037593865057588398190801339154809487360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198630372764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1557865511436887745993438077247094231290604366337632325093412846946036255466555820760349159952068625734299037593865057588398190801339154809487360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((134464735169144974056818895986650610129634217591611599145113519989669030461192803635479346446400311107172953166786845120442501420055597919423943114859639 : Int) * 1198630372764 + (1 : Int) * 1557865511436887745993438077247094231290604366337632325093412846946036255466555820760349159952068625734299037593865057588398190801339154809487360000000000) * (1557865511436887745993438077247094231290604366337632325093412846946036255466555820760349159952068625734299037593865057588398190801339154809487360000000000 : Int) = (134464735170444678742129434210202471599112710056016661061509014947949008618479254360673975059324907431082620486869831641870696429298411602890183114859639 : Int) * 1557865511436887745993438077247094231290604366337632325093412846946036255466555820760349159952068625734299037593865057588398190801339154809487360000000000 * 1198630372764 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogP6) / ((1 : Rat) - (q11EdgeS000G007082F03LogY ^ 2))))) + ((q11EdgeS000G007082F03LogUp - q11EdgeS000G007082F03LogDown) / q11EdgeS000G007082F03LogDown)) = N3.frac (134464735170444678742129434210202471599112710056016661061509014947949008618479254360673975059324907431082620486869831641870696429298411602890183114859639) (1557865511436887745993438077247094231290604366337632325093412846946036255466555820760349159952068625734299037593865057588398190801339154809487360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G007082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1557865511436887745993438077247094231290604366337632325093412846946036255466555820760349159952068625734299037593865057588398190801339154809487360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (15213530385125856894467168723116154602447308265015940674740359833457385307290584187112784765156920173186514039002588453011701082044327683686400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((134464735170444678742129434210202471599112710056016661061509014947949008618479254360673975059324907431082620486869831641870696429298411602890183114859639 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1557865511436887745993438077247094231290604366337632325093412846946036255466555820760349159952068625734299037593865057588398190801339154809487360000000000) * (15213530385125856894467168723116154602447308265015940674740359833457385307290584187112784765156920173186514039002588453011701082044327683686400000000000000000000 : Int) = (54039210643464106967455698989243862201900384961681661406874585456931458335689118640655418166720358543725525975011602947126285637049993727324457610408873556501951 : Int) * 1557865511436887745993438077247094231290604366337632325093412846946036255466555820760349159952068625734299037593865057588398190801339154809487360000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogP6) / ((1 : Rat) - (q11EdgeS000G007082F03LogY ^ 2))))) + ((q11EdgeS000G007082F03LogUp - q11EdgeS000G007082F03LogDown) / q11EdgeS000G007082F03LogDown)) + ((q11EdgeS000G007082F03LogK : Rat) * L2.hi)) = N3.frac (54039210643464106967455698989243862201900384961681661406874585456931458335689118640655418166720358543725525975011602947126285637049993727324457610408873556501951) (15213530385125856894467168723116154602447308265015940674740359833457385307290584187112784765156920173186514039002588453011701082044327683686400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (15213530385125856894467168723116154602447308265015940674740359833457385307290584187112784765156920173186514039002588453011701082044327683686400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905519557538 : Int) * 15213530385125856894467168723116154602447308265015940674740359833457385307290584187112784765156920173186514039002588453011701082044327683686400000000000000000000 ≤ (54039210643451414429862763741482174731176473671153212571885853158825488558803394372510561575507143810580317589171998382004599407180989386602841727600837593864769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3753679625458793914981438034286114541128221477134510931329551500479921226903107919056709965507762503533443193748646625895772212276925993609730011267354008223744 rfl
  have hInt114 : (54039210643451414429862763741482174731176473671153212571885853158825488558803394372510561575507143810580317589171998382004599407180989386602841727600837593864769 : Int) * 1099511627776 < ((3905519557538 : Int)+1) * 15213530385125856894467168723116154602447308265015940674740359833457385307290584187112784765156920173186514039002588453011701082044327683686400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11459850759667062979485730688830040061319086787881429743410808332977464080387476268056074799649157669653070845253941827115928869767401690076669988732645991776255 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogP6) / ((1 : Rat) - (q11EdgeS000G007082F03LogY ^ 2))))) + ((q11EdgeS000G007082F03LogK : Rat) * L2.lo))) = N3.frac (3905519557538) 1099511627776 := root129_rdn_cert (3905519557538 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (15213530385125856894467168723116154602447308265015940674740359833457385307290584187112784765156920173186514039002588453011701082044327683686400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905519557540 : Int)-1) * 15213530385125856894467168723116154602447308265015940674740359833457385307290584187112784765156920173186514039002588453011701082044327683686400000000000000000000 < (54039210643464106967455698989243862201900384961681661406874585456931458335689118640655418166720358543725525975011602947126285637049993727324457610408873556501951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2495741909749244164733120775402008073040543006910441965789302793704765924270098098868275122664374819576012999851880294077545045466200085202205024022452529790975 rfl
  have hInt118 : (54039210643464106967455698989243862201900384961681661406874585456931458335689118640655418166720358543725525975011602947126285637049993727324457610408873556501951 : Int) * 1099511627776 ≤ (3905519557540 : Int) * 15213530385125856894467168723116154602447308265015940674740359833457385307290584187112784765156920173186514039002588453011701082044327683686400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12717788475376612729734047947714146529406765258105498708951057039752619383020486088244509642492545353610501039150708158934156036578127598484194975977547470209024 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogP6) / ((1 : Rat) - (q11EdgeS000G007082F03LogY ^ 2))))) + ((q11EdgeS000G007082F03LogUp - q11EdgeS000G007082F03LogDown) / q11EdgeS000G007082F03LogDown)) + ((q11EdgeS000G007082F03LogK : Rat) * L2.hi))) = N3.frac (3905519557540) 1099511627776 := root129_rup_cert (3905519557540 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G007082F03LogPositive.lo = N3.frac (1952759778769) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G007082F03LogPositive.hi = N3.frac (976379889385) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905519557538 : Int) * 549755813888 = (1952759778769 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogP6) / ((1 : Rat) - (q11EdgeS000G007082F03LogY ^ 2))))) + ((q11EdgeS000G007082F03LogK : Rat) * L2.lo))) = q11EdgeS000G007082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905519557540 : Int) * 274877906944 = (976379889385 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082F03LogY * q11EdgeS000G007082F03LogP6) / ((1 : Rat) - (q11EdgeS000G007082F03LogY ^ 2))))) + ((q11EdgeS000G007082F03LogUp - q11EdgeS000G007082F03LogDown) / q11EdgeS000G007082F03LogDown)) + ((q11EdgeS000G007082F03LogK : Rat) * L2.hi))) = q11EdgeS000G007082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G007082F03LogValue : QI := ⟨((1952759778769 : Rat) / 549755813888), ((976379889385 : Rat) / 274877906944)⟩
theorem q11EdgeS000G007082F03LogValue_exact : logI q11EdgeS000G007082F03LogArgument = q11EdgeS000G007082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G007082F03LogArgument q11EdgeS000G007082F03LogK q11EdgeS000G007082F03LogPositive q11EdgeS000G007082F03LogValue q11EdgeS000G007082F03LogK_exact q11EdgeS000G007082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F03LogArgument = N3.frac (872176098490914268108190460294500962403985561) (25001654585010863733774739594080414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001654585010863733774739594080414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001654585010863733774739594080414024999999 rfl
  have hInt7 : (0 : Int) * 25001654585010863733774739594080414025000000 < (872176098490914268108190460294500962403985561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872176098490914268108190460294500962403985560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G007082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082F03LogPositive.lo = N3.frac (1952759778769) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G007082F03LogPositive.hi = N3.frac (976379889385) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G007082F03LogValue.lo = N3.frac (1952759778769) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G007082F03LogValue.hi = N3.frac (976379889385) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1952759778769 : Int) * 549755813888 = (1952759778769 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G007082F03LogPositive.lo = q11EdgeS000G007082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (976379889385 : Int) * 274877906944 = (976379889385 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G007082F03LogPositive.hi = q11EdgeS000G007082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G007082F03AtanMagnitude : Rat := ((9844184747905552467223 : Rat) / 21955340650000000000)
def q11EdgeS000G007082F03AtanReduced : Rat := ((21955340650000000000 : Rat) / 9844184747905552467223)
def q11EdgeS000G007082F03AtanRatio : Rat := ((21955340650000000000 : Rat) / 9844184747905552467223)
def q11EdgeS000G007082F03AtanDown : Rat := ((2452224633 : Rat) / 1099511627776)
def q11EdgeS000G007082F03AtanUp : Rat := ((1226112317 : Rat) / 549755813888)
def q11EdgeS000G007082F03AtanIndex : Nat := 0
theorem q11EdgeS000G007082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G007082F03AtanArgument = q11EdgeS000G007082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G007082F03AtanArgument = N3.frac (9844184747905552467223) (21955340650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21955340650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21955340649999999999 rfl
  have hInt5 : (0 : Int) * 21955340650000000000 ≤ (9844184747905552467223 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9844184747905552467223 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G007082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G007082F03AtanMagnitude = N3.frac (9844184747905552467223) (21955340650000000000) := rfl
  have hInt8 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9844184747905552467223 : Int) * 21955340650000000000 = (9844184747905552467223 : Int) * 21955340650000000000 := rfl
  have hBridge11 : q11EdgeS000G007082F03AtanArgument = q11EdgeS000G007082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G007082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G007082F03AtanMagnitude = q11EdgeS000G007082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G007082F03AtanMagnitude = N3.frac (9844184747905552467223) (21955340650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21955340650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21955340649999999999 rfl
  have hInt5 : (1 : Int) * 21955340650000000000 < (9844184747905552467223 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9822229407255552467222 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G007082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9844184747905552467223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9844184747905552467223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21955340650000000000 * (9844184747905552467223 : Int) = (21955340650000000000 : Int) * 1 * (9844184747905552467223 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G007082F03AtanMagnitude) = N3.frac (21955340650000000000) (9844184747905552467223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G007082F03AtanReduced = N3.frac (21955340650000000000) (9844184747905552467223) := rfl
  have hInt14 : (9844184747905552467223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9844184747905552467223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21955340650000000000 : Int) * 9844184747905552467223 = (21955340650000000000 : Int) * 9844184747905552467223 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G007082F03AtanMagnitude) = q11EdgeS000G007082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G007082F03AtanIndex_exact : atIdx q11EdgeS000G007082F03AtanReduced = q11EdgeS000G007082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G007082F03AtanReduced = N3.frac (21955340650000000000) (9844184747905552467223) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9844184747905552467223 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9844184747905552467222 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (21955340650000000000 : Int) * 8 < (1 : Int) * 9844184747905552467223 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9668542022705552467222 rfl
  have hBridge13 : q11EdgeS000G007082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G007082F03AtanIndex]
theorem q11EdgeS000G007082F03AtanRatio_exact : (q11EdgeS000G007082F03AtanReduced - (q11EdgeS000G007082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G007082F03AtanReduced * ((q11EdgeS000G007082F03AtanIndex : Rat) / 4)) = q11EdgeS000G007082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G007082F03AtanReduced = N3.frac (21955340650000000000) (9844184747905552467223) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G007082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G007082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G007082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G007082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9844184747905552467223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9844184747905552467223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21955340650000000000 : Int) * 1 - (0 : Int) * 9844184747905552467223) * (9844184747905552467223 : Int) = (21955340650000000000 : Int) * 9844184747905552467223 * 1 := rfl
  have hBridge16 : (q11EdgeS000G007082F03AtanReduced - ((q11EdgeS000G007082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (21955340650000000000) (9844184747905552467223) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9844184747905552467223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21955340650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9844184747905552467223 * 1 := rfl
  have hBridge22 : (q11EdgeS000G007082F03AtanReduced * ((q11EdgeS000G007082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G007082F03AtanReduced * ((q11EdgeS000G007082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9844184747905552467223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9844184747905552467223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21955340650000000000 : Int) * 1 * (9844184747905552467223 : Int) = (21955340650000000000 : Int) * 9844184747905552467223 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082F03AtanReduced - ((q11EdgeS000G007082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082F03AtanReduced * ((q11EdgeS000G007082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21955340650000000000) (9844184747905552467223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G007082F03AtanRatio = N3.frac (21955340650000000000) (9844184747905552467223) := rfl
  have hInt35 : (9844184747905552467223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9844184747905552467223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21955340650000000000 : Int) * 9844184747905552467223 = (21955340650000000000 : Int) * 9844184747905552467223 := rfl
  have hBridge38 : ((q11EdgeS000G007082F03AtanReduced - ((q11EdgeS000G007082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082F03AtanReduced * ((q11EdgeS000G007082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G007082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G007082F03AtanDown_exact : rdn q11EdgeS000G007082F03AtanRatio = q11EdgeS000G007082F03AtanDown := by
  have hBridge1 : q11EdgeS000G007082F03AtanRatio = N3.frac (21955340650000000000) (9844184747905552467223) := rfl
  have hInt2 : 0 < (9844184747905552467223 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2452224633 : Int) * 9844184747905552467223 ≤ (21955340650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5841190976801834295841 rfl
  have hInt4 : (21955340650000000000 : Int) * 1099511627776 < ((2452224633 : Int)+1) * 9844184747905552467223 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4002993771103718171381 rfl
  have hBridge5 : (rdn q11EdgeS000G007082F03AtanRatio) = N3.frac (2452224633) 1099511627776 := root129_rdn_cert (2452224633 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082F03AtanDown = N3.frac (2452224633) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2452224633 : Int) * 1099511627776 = (2452224633 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G007082F03AtanRatio) = q11EdgeS000G007082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G007082F03AtanUp_exact : rup q11EdgeS000G007082F03AtanRatio = q11EdgeS000G007082F03AtanUp := by
  have hBridge1 : q11EdgeS000G007082F03AtanRatio = N3.frac (21955340650000000000) (9844184747905552467223) := rfl
  have hInt2 : 0 < (9844184747905552467223 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2452224634 : Int)-1) * 9844184747905552467223 < (21955340650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5841190976801834295840 rfl
  have hInt4 : (21955340650000000000 : Int) * 1099511627776 ≤ (2452224634 : Int) * 9844184747905552467223 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4002993771103718171382 rfl
  have hBridge5 : (rup q11EdgeS000G007082F03AtanRatio) = N3.frac (2452224634) 1099511627776 := root129_rup_cert (2452224634 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082F03AtanUp = N3.frac (1226112317) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2452224634 : Int) * 549755813888 = (1226112317 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G007082F03AtanRatio) = q11EdgeS000G007082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G007082F03AtanH0 : Rat := ((994164554683627076178136733745860404703812830460545460448348127635255111856899941279005652587888927630117939316129664945677 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G007082F03AtanH1 : Rat := ((822352554516834033931627239094696172607358385048376231858673263778594886803871991543312453625760041 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G007082F03AtanH2 : Rat := ((136046740616684416959435760995604337274446920772582125593659466162348979757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G007082F03AtanH3 : Rat := ((16076455814045911629561780533961659805667301857191 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G007082F03AtanH4 : Rat := ((13298129895110064693905735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G007082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082F03AtanP1 : Rat := ((6013405650691984689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G007082F03AtanP2 : Rat := ((36161047519774291777571028509810426721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G007082F03AtanP3 : Rat := ((217451047490352104121879400763102845811743675233488474769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G007082F03AtanP4 : Rat := ((1307621357727374458886233408438731299767980338434879063039949569448110811841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G007082F03AtanP5 : Rat := ((7863257661523318689288903647243157988376502110257725561401113451824647835140991163419331902449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G007082F03AtanP6 : Rat := ((47284958054651366120356568624093082792634414505025309274753413479946839997311700223440445822782539999953949603361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G007082F03AtanH6_exact : hsum (-q11EdgeS000G007082F03AtanDown ^ 2) 6 0 = q11EdgeS000G007082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G007082F03AtanDown = N3.frac (2452224633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2452224633 : Int) * (2452224633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6013405650691984689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F03AtanDown ^ 2) = (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) := pow_two q11EdgeS000G007082F03AtanDown
  have hBridge8 : (q11EdgeS000G007082F03AtanDown ^ 2) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F03AtanDown ^ 2)) = N3.frac (-6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G007082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G007082F03AtanH5_exact : hsum (-q11EdgeS000G007082F03AtanDown ^ 2) 5 1 = q11EdgeS000G007082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G007082F03AtanDown = N3.frac (2452224633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2452224633 : Int) * (2452224633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6013405650691984689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F03AtanDown ^ 2) = (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) := pow_two q11EdgeS000G007082F03AtanDown
  have hBridge8 : (q11EdgeS000G007082F03AtanDown ^ 2) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F03AtanDown ^ 2)) = N3.frac (-6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6013405650691984689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F03AtanDown ^ 2)) * q11EdgeS000G007082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082F03AtanDown ^ 2)) * q11EdgeS000G007082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082F03AtanDown ^ 2)) * q11EdgeS000G007082F03AtanH6)) = q11EdgeS000G007082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F03AtanDown ^ 2) 5 0 q11EdgeS000G007082F03AtanH6 q11EdgeS000G007082F03AtanH5 q11EdgeS000G007082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9b0a4c97e962207e : q11EdgeS000G007082F03AtanH4 = N3.frac (13298129895110064693905735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G007082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F03AtanH4_exact : hsum (-q11EdgeS000G007082F03AtanDown ^ 2) 4 2 = q11EdgeS000G007082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G007082F03AtanDown = N3.frac (2452224633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2452224633 : Int) * (2452224633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6013405650691984689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F03AtanDown ^ 2) = (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) := pow_two q11EdgeS000G007082F03AtanDown
  have hBridge8 : (q11EdgeS000G007082F03AtanDown ^ 2) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F03AtanDown ^ 2)) = N3.frac (-6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F03AtanH4 = N3.frac (13298129895110064693905735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b0a4c97e962207e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6013405650691984689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6013405650691984689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F03AtanDown ^ 2)) * q11EdgeS000G007082F03AtanH5) = N3.frac (-6013405650691984689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6013405650691984689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298129895110064693905735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082F03AtanDown ^ 2)) * q11EdgeS000G007082F03AtanH5)) = N3.frac (13298129895110064693905735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298129895110064693905735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298129895110064693905735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082F03AtanDown ^ 2)) * q11EdgeS000G007082F03AtanH5)) = q11EdgeS000G007082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F03AtanDown ^ 2) 4 1 q11EdgeS000G007082F03AtanH5 q11EdgeS000G007082F03AtanH4 q11EdgeS000G007082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bab417dfcaaae009 : q11EdgeS000G007082F03AtanH3 = N3.frac (16076455814045911629561780533961659805667301857191) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G007082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F03AtanH3_exact : hsum (-q11EdgeS000G007082F03AtanDown ^ 2) 3 3 = q11EdgeS000G007082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G007082F03AtanDown = N3.frac (2452224633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2452224633 : Int) * (2452224633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6013405650691984689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F03AtanDown ^ 2) = (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) := pow_two q11EdgeS000G007082F03AtanDown
  have hBridge8 : (q11EdgeS000G007082F03AtanDown ^ 2) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F03AtanDown ^ 2)) = N3.frac (-6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F03AtanH3 = N3.frac (16076455814045911629561780533961659805667301857191) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bab417dfcaaae009
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F03AtanH4 = N3.frac (13298129895110064693905735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b0a4c97e962207e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6013405650691984689 : Int) * (13298129895110064693905735 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8885227717210096964660845350487221136587935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F03AtanDown ^ 2)) * q11EdgeS000G007082F03AtanH4) = N3.frac (-8885227717210096964660845350487221136587935) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8885227717210096964660845350487221136587935 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076455814045911629561780533961659805667301857191 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082F03AtanDown ^ 2)) * q11EdgeS000G007082F03AtanH4)) = N3.frac (16076455814045911629561780533961659805667301857191) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076455814045911629561780533961659805667301857191 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076455814045911629561780533961659805667301857191 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082F03AtanDown ^ 2)) * q11EdgeS000G007082F03AtanH4)) = q11EdgeS000G007082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F03AtanDown ^ 2) 3 2 q11EdgeS000G007082F03AtanH4 q11EdgeS000G007082F03AtanH3 q11EdgeS000G007082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0bbc08933f17de17 : q11EdgeS000G007082F03AtanH2 = N3.frac (136046740616684416959435760995604337274446920772582125593659466162348979757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G007082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F03AtanH2_exact : hsum (-q11EdgeS000G007082F03AtanDown ^ 2) 2 4 = q11EdgeS000G007082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G007082F03AtanDown = N3.frac (2452224633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2452224633 : Int) * (2452224633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6013405650691984689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F03AtanDown ^ 2) = (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) := pow_two q11EdgeS000G007082F03AtanDown
  have hBridge8 : (q11EdgeS000G007082F03AtanDown ^ 2) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F03AtanDown ^ 2)) = N3.frac (-6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F03AtanH2 = N3.frac (136046740616684416959435760995604337274446920772582125593659466162348979757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0bbc08933f17de17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F03AtanH3 = N3.frac (16076455814045911629561780533961659805667301857191) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bab417dfcaaae009
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6013405650691984689 : Int) * (16076455814045911629561780533961659805667301857191 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-96674250235283695629312320077688853867857368106836340842267436548599 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F03AtanDown ^ 2)) * q11EdgeS000G007082F03AtanH3) = N3.frac (-96674250235283695629312320077688853867857368106836340842267436548599) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-96674250235283695629312320077688853867857368106836340842267436548599 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136046740616684416959435760995604337274446920772582125593659466162348979757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082F03AtanDown ^ 2)) * q11EdgeS000G007082F03AtanH3)) = N3.frac (136046740616684416959435760995604337274446920772582125593659466162348979757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136046740616684416959435760995604337274446920772582125593659466162348979757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136046740616684416959435760995604337274446920772582125593659466162348979757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082F03AtanDown ^ 2)) * q11EdgeS000G007082F03AtanH3)) = q11EdgeS000G007082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F03AtanDown ^ 2) 2 3 q11EdgeS000G007082F03AtanH3 q11EdgeS000G007082F03AtanH2 q11EdgeS000G007082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6751f0d142c65241 : q11EdgeS000G007082F03AtanH1 = N3.frac (822352554516834033931627239094696172607358385048376231858673263778594886803871991543312453625760041) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G007082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F03AtanH1_exact : hsum (-q11EdgeS000G007082F03AtanDown ^ 2) 1 5 = q11EdgeS000G007082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G007082F03AtanDown = N3.frac (2452224633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2452224633 : Int) * (2452224633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6013405650691984689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F03AtanDown ^ 2) = (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) := pow_two q11EdgeS000G007082F03AtanDown
  have hBridge8 : (q11EdgeS000G007082F03AtanDown ^ 2) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F03AtanDown ^ 2)) = N3.frac (-6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F03AtanH1 = N3.frac (822352554516834033931627239094696172607358385048376231858673263778594886803871991543312453625760041) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6751f0d142c65241
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F03AtanH2 = N3.frac (136046740616684416959435760995604337274446920772582125593659466162348979757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0bbc08933f17de17
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6013405650691984689 : Int) * (136046740616684416959435760995604337274446920772582125593659466162348979757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-818104238782596818705926860463838227618686311694856979251744319902540558206738509316614940573 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F03AtanDown ^ 2)) * q11EdgeS000G007082F03AtanH2) = N3.frac (-818104238782596818705926860463838227618686311694856979251744319902540558206738509316614940573) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-818104238782596818705926860463838227618686311694856979251744319902540558206738509316614940573 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822352554516834033931627239094696172607358385048376231858673263778594886803871991543312453625760041 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082F03AtanDown ^ 2)) * q11EdgeS000G007082F03AtanH2)) = N3.frac (822352554516834033931627239094696172607358385048376231858673263778594886803871991543312453625760041) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822352554516834033931627239094696172607358385048376231858673263778594886803871991543312453625760041 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822352554516834033931627239094696172607358385048376231858673263778594886803871991543312453625760041 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082F03AtanDown ^ 2)) * q11EdgeS000G007082F03AtanH2)) = q11EdgeS000G007082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F03AtanDown ^ 2) 1 4 q11EdgeS000G007082F03AtanH2 q11EdgeS000G007082F03AtanH1 q11EdgeS000G007082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_054758419f8520a3 : q11EdgeS000G007082F03AtanH0 = N3.frac (994164554683627076178136733745860404703812830460545460448348127635255111856899941279005652587888927630117939316129664945677) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G007082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F03AtanH0_exact : hsum (-q11EdgeS000G007082F03AtanDown ^ 2) 0 6 = q11EdgeS000G007082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G007082F03AtanDown = N3.frac (2452224633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2452224633 : Int) * (2452224633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6013405650691984689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F03AtanDown ^ 2) = (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) := pow_two q11EdgeS000G007082F03AtanDown
  have hBridge8 : (q11EdgeS000G007082F03AtanDown ^ 2) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F03AtanDown ^ 2)) = N3.frac (-6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F03AtanH0 = N3.frac (994164554683627076178136733745860404703812830460545460448348127635255111856899941279005652587888927630117939316129664945677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_054758419f8520a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F03AtanH1 = N3.frac (822352554516834033931627239094696172607358385048376231858673263778594886803871991543312453625760041) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6751f0d142c65241
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6013405650691984689 : Int) * (822352554516834033931627239094696172607358385048376231858673263778594886803871991543312453625760041 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1648379832730839392147475299166913123899778705591991455724632894222619583918653407808424964137472704781893378120004083 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F03AtanDown ^ 2)) * q11EdgeS000G007082F03AtanH1) = N3.frac (-1648379832730839392147475299166913123899778705591991455724632894222619583918653407808424964137472704781893378120004083) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1648379832730839392147475299166913123899778705591991455724632894222619583918653407808424964137472704781893378120004083 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994164554683627076178136733745860404703812830460545460448348127635255111856899941279005652587888927630117939316129664945677 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082F03AtanDown ^ 2)) * q11EdgeS000G007082F03AtanH1)) = N3.frac (994164554683627076178136733745860404703812830460545460448348127635255111856899941279005652587888927630117939316129664945677) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994164554683627076178136733745860404703812830460545460448348127635255111856899941279005652587888927630117939316129664945677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994164554683627076178136733745860404703812830460545460448348127635255111856899941279005652587888927630117939316129664945677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082F03AtanDown ^ 2)) * q11EdgeS000G007082F03AtanH1)) = q11EdgeS000G007082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F03AtanDown ^ 2) 0 5 q11EdgeS000G007082F03AtanH1 q11EdgeS000G007082F03AtanH0 q11EdgeS000G007082F03AtanH1_exact hBridge33
theorem q11EdgeS000G007082F03AtanP0_exact : (q11EdgeS000G007082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G007082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G007082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0d7dcc63b43db522 : q11EdgeS000G007082F03AtanP1 = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G007082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F03AtanP1_exact : (q11EdgeS000G007082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G007082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G007082F03AtanP1 = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0d7dcc63b43db522
  have hBridge2 : q11EdgeS000G007082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082F03AtanDown = N3.frac (2452224633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2452224633 : Int) * (2452224633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6013405650691984689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F03AtanDown ^ 2) = (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) := pow_two q11EdgeS000G007082F03AtanDown
  have hBridge10 : (q11EdgeS000G007082F03AtanDown ^ 2) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6013405650691984689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6013405650691984689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F03AtanP0 * (q11EdgeS000G007082F03AtanDown ^ 2)) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6013405650691984689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6013405650691984689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F03AtanP0 * (q11EdgeS000G007082F03AtanDown ^ 2)) = q11EdgeS000G007082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F03AtanDown ^ 2) 0 q11EdgeS000G007082F03AtanP0 q11EdgeS000G007082F03AtanP1 q11EdgeS000G007082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4a18020db1872fe0 : q11EdgeS000G007082F03AtanP2 = N3.frac (36161047519774291777571028509810426721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G007082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F03AtanP2_exact : (q11EdgeS000G007082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G007082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G007082F03AtanP2 = N3.frac (36161047519774291777571028509810426721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4a18020db1872fe0
  have hBridge2 : q11EdgeS000G007082F03AtanP1 = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0d7dcc63b43db522
  have hBridge3 : q11EdgeS000G007082F03AtanDown = N3.frac (2452224633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2452224633 : Int) * (2452224633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6013405650691984689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F03AtanDown ^ 2) = (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) := pow_two q11EdgeS000G007082F03AtanDown
  have hBridge10 : (q11EdgeS000G007082F03AtanDown ^ 2) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6013405650691984689 : Int) * (6013405650691984689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (36161047519774291777571028509810426721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F03AtanP1 * (q11EdgeS000G007082F03AtanDown ^ 2)) = N3.frac (36161047519774291777571028509810426721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36161047519774291777571028509810426721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (36161047519774291777571028509810426721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F03AtanP1 * (q11EdgeS000G007082F03AtanDown ^ 2)) = q11EdgeS000G007082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F03AtanDown ^ 2) 1 q11EdgeS000G007082F03AtanP1 q11EdgeS000G007082F03AtanP2 q11EdgeS000G007082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b0bfbbb50cd0b0dc : q11EdgeS000G007082F03AtanP3 = N3.frac (217451047490352104121879400763102845811743675233488474769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G007082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F03AtanP3_exact : (q11EdgeS000G007082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G007082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G007082F03AtanP3 = N3.frac (217451047490352104121879400763102845811743675233488474769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b0bfbbb50cd0b0dc
  have hBridge2 : q11EdgeS000G007082F03AtanP2 = N3.frac (36161047519774291777571028509810426721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4a18020db1872fe0
  have hBridge3 : q11EdgeS000G007082F03AtanDown = N3.frac (2452224633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2452224633 : Int) * (2452224633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6013405650691984689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F03AtanDown ^ 2) = (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) := pow_two q11EdgeS000G007082F03AtanDown
  have hBridge10 : (q11EdgeS000G007082F03AtanDown ^ 2) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36161047519774291777571028509810426721 : Int) * (6013405650691984689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (217451047490352104121879400763102845811743675233488474769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F03AtanP2 * (q11EdgeS000G007082F03AtanDown ^ 2)) = N3.frac (217451047490352104121879400763102845811743675233488474769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217451047490352104121879400763102845811743675233488474769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (217451047490352104121879400763102845811743675233488474769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F03AtanP2 * (q11EdgeS000G007082F03AtanDown ^ 2)) = q11EdgeS000G007082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F03AtanDown ^ 2) 2 q11EdgeS000G007082F03AtanP2 q11EdgeS000G007082F03AtanP3 q11EdgeS000G007082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6c5e45802a09d4df : q11EdgeS000G007082F03AtanP4 = N3.frac (1307621357727374458886233408438731299767980338434879063039949569448110811841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G007082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F03AtanP4_exact : (q11EdgeS000G007082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G007082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G007082F03AtanP4 = N3.frac (1307621357727374458886233408438731299767980338434879063039949569448110811841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6c5e45802a09d4df
  have hBridge2 : q11EdgeS000G007082F03AtanP3 = N3.frac (217451047490352104121879400763102845811743675233488474769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b0bfbbb50cd0b0dc
  have hBridge3 : q11EdgeS000G007082F03AtanDown = N3.frac (2452224633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2452224633 : Int) * (2452224633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6013405650691984689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F03AtanDown ^ 2) = (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) := pow_two q11EdgeS000G007082F03AtanDown
  have hBridge10 : (q11EdgeS000G007082F03AtanDown ^ 2) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (217451047490352104121879400763102845811743675233488474769 : Int) * (6013405650691984689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1307621357727374458886233408438731299767980338434879063039949569448110811841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F03AtanP3 * (q11EdgeS000G007082F03AtanDown ^ 2)) = N3.frac (1307621357727374458886233408438731299767980338434879063039949569448110811841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1307621357727374458886233408438731299767980338434879063039949569448110811841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1307621357727374458886233408438731299767980338434879063039949569448110811841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F03AtanP3 * (q11EdgeS000G007082F03AtanDown ^ 2)) = q11EdgeS000G007082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F03AtanDown ^ 2) 3 q11EdgeS000G007082F03AtanP3 q11EdgeS000G007082F03AtanP4 q11EdgeS000G007082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9ddeb3432a8bc66e : q11EdgeS000G007082F03AtanP5 = N3.frac (7863257661523318689288903647243157988376502110257725561401113451824647835140991163419331902449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G007082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F03AtanP5_exact : (q11EdgeS000G007082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G007082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G007082F03AtanP5 = N3.frac (7863257661523318689288903647243157988376502110257725561401113451824647835140991163419331902449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ddeb3432a8bc66e
  have hBridge2 : q11EdgeS000G007082F03AtanP4 = N3.frac (1307621357727374458886233408438731299767980338434879063039949569448110811841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6c5e45802a09d4df
  have hBridge3 : q11EdgeS000G007082F03AtanDown = N3.frac (2452224633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2452224633 : Int) * (2452224633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6013405650691984689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F03AtanDown ^ 2) = (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) := pow_two q11EdgeS000G007082F03AtanDown
  have hBridge10 : (q11EdgeS000G007082F03AtanDown ^ 2) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1307621357727374458886233408438731299767980338434879063039949569448110811841 : Int) * (6013405650691984689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7863257661523318689288903647243157988376502110257725561401113451824647835140991163419331902449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F03AtanP4 * (q11EdgeS000G007082F03AtanDown ^ 2)) = N3.frac (7863257661523318689288903647243157988376502110257725561401113451824647835140991163419331902449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7863257661523318689288903647243157988376502110257725561401113451824647835140991163419331902449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7863257661523318689288903647243157988376502110257725561401113451824647835140991163419331902449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F03AtanP4 * (q11EdgeS000G007082F03AtanDown ^ 2)) = q11EdgeS000G007082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F03AtanDown ^ 2) 4 q11EdgeS000G007082F03AtanP4 q11EdgeS000G007082F03AtanP5 q11EdgeS000G007082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9f929f3529eaaff7 : q11EdgeS000G007082F03AtanP6 = N3.frac (47284958054651366120356568624093082792634414505025309274753413479946839997311700223440445822782539999953949603361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G007082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F03AtanP6_exact : (q11EdgeS000G007082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G007082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G007082F03AtanP6 = N3.frac (47284958054651366120356568624093082792634414505025309274753413479946839997311700223440445822782539999953949603361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9f929f3529eaaff7
  have hBridge2 : q11EdgeS000G007082F03AtanP5 = N3.frac (7863257661523318689288903647243157988376502110257725561401113451824647835140991163419331902449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ddeb3432a8bc66e
  have hBridge3 : q11EdgeS000G007082F03AtanDown = N3.frac (2452224633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2452224633 : Int) * (2452224633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6013405650691984689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F03AtanDown ^ 2) = (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanDown) := pow_two q11EdgeS000G007082F03AtanDown
  have hBridge10 : (q11EdgeS000G007082F03AtanDown ^ 2) = N3.frac (6013405650691984689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7863257661523318689288903647243157988376502110257725561401113451824647835140991163419331902449 : Int) * (6013405650691984689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (47284958054651366120356568624093082792634414505025309274753413479946839997311700223440445822782539999953949603361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F03AtanP5 * (q11EdgeS000G007082F03AtanDown ^ 2)) = N3.frac (47284958054651366120356568624093082792634414505025309274753413479946839997311700223440445822782539999953949603361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47284958054651366120356568624093082792634414505025309274753413479946839997311700223440445822782539999953949603361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (47284958054651366120356568624093082792634414505025309274753413479946839997311700223440445822782539999953949603361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F03AtanP5 * (q11EdgeS000G007082F03AtanDown ^ 2)) = q11EdgeS000G007082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F03AtanDown ^ 2) 5 q11EdgeS000G007082F03AtanP5 q11EdgeS000G007082F03AtanP6 q11EdgeS000G007082F03AtanP5_exact hBridge19
def q11EdgeS000G007082F03AtanSeries : QI := ⟨((38314356081728081697101030804657700571492336059126156259989462680468703167471550276002654120709627887249292401114431424915532267680360566752721646925451971303 : Rat) / (5005 * 2 ^ 520)), ((38314356097352433191432571922722683990678095650034865092843292274619463685434039650581163884549622930199350093171266830022418864830914135096003426749753767193 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G007082F03AtanShifted : QI := ⟨((38314356081728081697101030804657700571492336059126156259989462680468703167471550276002654120709627887249292401114431424915532267680360566752721646925451971303 : Rat) / (5005 * 2 ^ 520)), ((38314356097352433191432571922722683990678095650034865092843292274619463685434039650581163884549622930199350093171266830022418864830914135096003426749753767193 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G007082F03AtanPositive : QI := ⟨((513966388951928389633412811220002442185754281281713961363478348582075091208341112865876060967323778339710537050324983939643019206821785374790039946708114735915398983278374923 : Rat) / (95462799072265625 * 2 ^ 520)), ((513966388952226400489664095282205834929397027126353065090131211870710228183686928780175789720339356922381389429090725011806797639542665078398224201443503611907121710653263861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G007082F03AtanValue : QI := ⟨((862328302805 : Rat) / 549755813888), ((431164151403 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_91154aa3900d9471 : q11EdgeS000G007082F03AtanSeries.lo = N3.frac (38314356081728081697101030804657700571492336059126156259989462680468703167471550276002654120709627887249292401114431424915532267680360566752721646925451971303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2467e6cc1aeb2f2 : q11EdgeS000G007082F03AtanSeries.hi = N3.frac (38314356097352433191432571922722683990678095650034865092843292274619463685434039650581163884549622930199350093171266830022418864830914135096003426749753767193) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F03AtanSeries_exact : atser q11EdgeS000G007082F03AtanRatio = q11EdgeS000G007082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G007082F03AtanRatio q11EdgeS000G007082F03AtanDown q11EdgeS000G007082F03AtanUp q11EdgeS000G007082F03AtanH0 q11EdgeS000G007082F03AtanP6 q11EdgeS000G007082F03AtanSeries
    q11EdgeS000G007082F03AtanDown_exact q11EdgeS000G007082F03AtanUp_exact q11EdgeS000G007082F03AtanH0_exact q11EdgeS000G007082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F03AtanDown = N3.frac (2452224633) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G007082F03AtanUp = N3.frac (1226112317) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G007082F03AtanH0 = N3.frac (994164554683627076178136733745860404703812830460545460448348127635255111856899941279005652587888927630117939316129664945677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_054758419f8520a3
  have hBridge7 : q11EdgeS000G007082F03AtanP6 = N3.frac (47284958054651366120356568624093082792634414505025309274753413479946839997311700223440445822782539999953949603361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9f929f3529eaaff7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (2452224633 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2452224633 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G007082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (2452224633 : Int) * (994164554683627076178136733745860404703812830460545460448348127635255111856899941279005652587888927630117939316129664945677 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (2437914810250665837989794394533761246194038891876802312727766502746600624534660407020631187022261425802529523486212338601825746261541 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanH0) = N3.frac (2437914810250665837989794394533761246194038891876802312727766502746600624534660407020631187022261425802529523486212338601825746261541) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2452224633 : Int) * (47284958054651366120356568624093082792634414505025309274753413479946839997311700223440445822782539999953949603361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (115953338911987840227440020323355974909006542212755565691993685536359892571917405067032265255129297190194894083002423791513 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanP6) = N3.frac (115953338911987840227440020323355974909006542212755565691993685536359892571917405067032265255129297190194894083002423791513) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (115953338911987840227440020323355974909006542212755565691993685536359892571917405067032265255129297190194894083002423791513 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (115953338911987840227440020323355974909006542212755565691993685536359892571917405067032265255129297190194894083002423791513 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanP6) / (13 : Rat)) = N3.frac (115953338911987840227440020323355974909006542212755565691993685536359892571917405067032265255129297190194894083002423791513) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((2437914810250665837989794394533761246194038891876802312727766502746600624534660407020631187022261425802529523486212338601825746261541 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (115953338911987840227440020323355974909006542212755565691993685536359892571917405067032265255129297190194894083002423791513 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (38314356081728081697101030804657700571492336059126156259989462680468703167471550276002654120709627887249292401114431424915532267680360566752721646925451971303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanH0) - ((q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanP6) / (13 : Rat))) = N3.frac (38314356081728081697101030804657700571492336059126156259989462680468703167471550276002654120709627887249292401114431424915532267680360566752721646925451971303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((2437914810250665837989794394533761246194038891876802312727766502746600624534660407020631187022261425802529523486212338601825746261541 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (115953338911987840227440020323355974909006542212755565691993685536359892571917405067032265255129297190194894083002423791513 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (38314356081728081697101030804657789855563298289763131388805111664569383102509054097788236955847490884366572777516333039759778717239197016821165558791771436313 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanH0) + ((q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanP6) / (13 : Rat))) = N3.frac (38314356081728081697101030804657789855563298289763131388805111664569383102509054097788236955847490884366572777516333039759778717239197016821165558791771436313) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1226112317 : Int) * 1099511627776 - (2452224633 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G007082F03AtanUp - q11EdgeS000G007082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((38314356081728081697101030804657789855563298289763131388805111664569383102509054097788236955847490884366572777516333039759778717239197016821165558791771436313 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (38314356097352433191432571922722683990678095650034865092843292274619463685434039650581163884549622930199350093171266830022418864830914135096003426749753767193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanH0) + ((q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G007082F03AtanUp - q11EdgeS000G007082F03AtanDown)) = N3.frac (38314356097352433191432571922722683990678095650034865092843292274619463685434039650581163884549622930199350093171266830022418864830914135096003426749753767193) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G007082F03AtanSeries.lo = N3.frac (38314356081728081697101030804657700571492336059126156259989462680468703167471550276002654120709627887249292401114431424915532267680360566752721646925451971303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91154aa3900d9471
  have hBridge52 : q11EdgeS000G007082F03AtanSeries.hi = N3.frac (38314356097352433191432571922722683990678095650034865092843292274619463685434039650581163884549622930199350093171266830022418864830914135096003426749753767193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2467e6cc1aeb2f2
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (38314356081728081697101030804657700571492336059126156259989462680468703167471550276002654120709627887249292401114431424915532267680360566752721646925451971303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (38314356081728081697101030804657700571492336059126156259989462680468703167471550276002654120709627887249292401114431424915532267680360566752721646925451971303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanH0) - ((q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanP6) / (13 : Rat))) = q11EdgeS000G007082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (38314356097352433191432571922722683990678095650034865092843292274619463685434039650581163884549622930199350093171266830022418864830914135096003426749753767193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (38314356097352433191432571922722683990678095650034865092843292274619463685434039650581163884549622930199350093171266830022418864830914135096003426749753767193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanH0) + ((q11EdgeS000G007082F03AtanDown * q11EdgeS000G007082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G007082F03AtanUp - q11EdgeS000G007082F03AtanDown)) = q11EdgeS000G007082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a356392fc3057097 : q11EdgeS000G007082F03AtanShifted.lo = N3.frac (38314356081728081697101030804657700571492336059126156259989462680468703167471550276002654120709627887249292401114431424915532267680360566752721646925451971303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_736160b462e22cd3 : q11EdgeS000G007082F03AtanShifted.hi = N3.frac (38314356097352433191432571922722683990678095650034865092843292274619463685434039650581163884549622930199350093171266830022418864830914135096003426749753767193) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F03AtanShifted_exact : atanS q11EdgeS000G007082F03AtanReduced = q11EdgeS000G007082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G007082F03AtanReduced q11EdgeS000G007082F03AtanRatio q11EdgeS000G007082F03AtanIndex q11EdgeS000G007082F03AtanSeries q11EdgeS000G007082F03AtanShifted
    q11EdgeS000G007082F03AtanIndex_exact q11EdgeS000G007082F03AtanRatio_exact q11EdgeS000G007082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F03AtanSeries.lo = N3.frac (38314356081728081697101030804657700571492336059126156259989462680468703167471550276002654120709627887249292401114431424915532267680360566752721646925451971303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91154aa3900d9471
  have hBridge5 : q11EdgeS000G007082F03AtanSeries.hi = N3.frac (38314356097352433191432571922722683990678095650034865092843292274619463685434039650581163884549622930199350093171266830022418864830914135096003426749753767193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2467e6cc1aeb2f2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (38314356081728081697101030804657700571492336059126156259989462680468703167471550276002654120709627887249292401114431424915532267680360566752721646925451971303 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (38314356081728081697101030804657700571492336059126156259989462680468703167471550276002654120709627887249292401114431424915532267680360566752721646925451971303 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G007082F03AtanSeries.lo) = N3.frac (38314356081728081697101030804657700571492336059126156259989462680468703167471550276002654120709627887249292401114431424915532267680360566752721646925451971303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (38314356097352433191432571922722683990678095650034865092843292274619463685434039650581163884549622930199350093171266830022418864830914135096003426749753767193 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (38314356097352433191432571922722683990678095650034865092843292274619463685434039650581163884549622930199350093171266830022418864830914135096003426749753767193 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G007082F03AtanSeries.hi) = N3.frac (38314356097352433191432571922722683990678095650034865092843292274619463685434039650581163884549622930199350093171266830022418864830914135096003426749753767193) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G007082F03AtanShifted.lo = N3.frac (38314356081728081697101030804657700571492336059126156259989462680468703167471550276002654120709627887249292401114431424915532267680360566752721646925451971303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a356392fc3057097
  have hBridge17 : q11EdgeS000G007082F03AtanShifted.hi = N3.frac (38314356097352433191432571922722683990678095650034865092843292274619463685434039650581163884549622930199350093171266830022418864830914135096003426749753767193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_736160b462e22cd3
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (38314356081728081697101030804657700571492336059126156259989462680468703167471550276002654120709627887249292401114431424915532267680360566752721646925451971303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (38314356081728081697101030804657700571492336059126156259989462680468703167471550276002654120709627887249292401114431424915532267680360566752721646925451971303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G007082F03AtanSeries.lo) = q11EdgeS000G007082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (38314356097352433191432571922722683990678095650034865092843292274619463685434039650581163884549622930199350093171266830022418864830914135096003426749753767193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (38314356097352433191432571922722683990678095650034865092843292274619463685434039650581163884549622930199350093171266830022418864830914135096003426749753767193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G007082F03AtanSeries.hi) = q11EdgeS000G007082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G007082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_628f69287dd52616 : q11EdgeS000G007082F03AtanPositive.lo = N3.frac (513966388951928389633412811220002442185754281281713961363478348582075091208341112865876060967323778339710537050324983939643019206821785374790039946708114735915398983278374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7abee4bdc748758f : q11EdgeS000G007082F03AtanPositive.hi = N3.frac (513966388952226400489664095282205834929397027126353065090131211870710228183686928780175789720339356922381389429090725011806797639542665078398224201443503611907121710653263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F03AtanPositive_exact : atanP q11EdgeS000G007082F03AtanMagnitude = q11EdgeS000G007082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G007082F03AtanMagnitude q11EdgeS000G007082F03AtanReduced q11EdgeS000G007082F03AtanShifted q11EdgeS000G007082F03AtanPositive
    q11EdgeS000G007082F03AtanReduced_exact q11EdgeS000G007082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F03AtanMagnitude = N3.frac (9844184747905552467223) (21955340650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21955340650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21955340649999999999 rfl
  have hInt7 : (1 : Int) * 21955340650000000000 < (9844184747905552467223 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9822229407255552467222 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G007082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G007082F03AtanShifted.lo = N3.frac (38314356081728081697101030804657700571492336059126156259989462680468703167471550276002654120709627887249292401114431424915532267680360566752721646925451971303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a356392fc3057097
  have hBridge24 : q11EdgeS000G007082F03AtanShifted.hi = N3.frac (38314356097352433191432571922722683990678095650034865092843292274619463685434039650581163884549622930199350093171266830022418864830914135096003426749753767193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_736160b462e22cd3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (38314356097352433191432571922722683990678095650034865092843292274619463685434039650581163884549622930199350093171266830022418864830914135096003426749753767193 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (513966388951928389633412811220002442185754281281713961363478348582075091208341112865876060967323778339710537050324983939643019206821785374790039946708114735915398983278374923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082F03AtanShifted.hi) = N3.frac (513966388951928389633412811220002442185754281281713961363478348582075091208341112865876060967323778339710537050324983939643019206821785374790039946708114735915398983278374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (38314356081728081697101030804657700571492336059126156259989462680468703167471550276002654120709627887249292401114431424915532267680360566752721646925451971303 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (513966388952226400489664095282205834929397027126353065090131211870710228183686928780175789720339356922381389429090725011806797639542665078398224201443503611907121710653263861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082F03AtanShifted.lo) = N3.frac (513966388952226400489664095282205834929397027126353065090131211870710228183686928780175789720339356922381389429090725011806797639542665078398224201443503611907121710653263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G007082F03AtanPositive.lo = N3.frac (513966388951928389633412811220002442185754281281713961363478348582075091208341112865876060967323778339710537050324983939643019206821785374790039946708114735915398983278374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_628f69287dd52616
  have hBridge46 : q11EdgeS000G007082F03AtanPositive.hi = N3.frac (513966388952226400489664095282205834929397027126353065090131211870710228183686928780175789720339356922381389429090725011806797639542665078398224201443503611907121710653263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7abee4bdc748758f
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (513966388951928389633412811220002442185754281281713961363478348582075091208341112865876060967323778339710537050324983939643019206821785374790039946708114735915398983278374923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (513966388951928389633412811220002442185754281281713961363478348582075091208341112865876060967323778339710537050324983939643019206821785374790039946708114735915398983278374923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082F03AtanShifted.hi) = q11EdgeS000G007082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (513966388952226400489664095282205834929397027126353065090131211870710228183686928780175789720339356922381389429090725011806797639542665078398224201443503611907121710653263861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (513966388952226400489664095282205834929397027126353065090131211870710228183686928780175789720339356922381389429090725011806797639542665078398224201443503611907121710653263861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082F03AtanShifted.lo) = q11EdgeS000G007082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G007082F03AtanValue_exact : atanI q11EdgeS000G007082F03AtanArgument = q11EdgeS000G007082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G007082F03AtanArgument q11EdgeS000G007082F03AtanMagnitude q11EdgeS000G007082F03AtanPositive q11EdgeS000G007082F03AtanValue
    q11EdgeS000G007082F03AtanMagnitude_exact q11EdgeS000G007082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F03AtanArgument = N3.frac (9844184747905552467223) (21955340650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21955340650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21955340649999999999 rfl
  have hInt7 : (0 : Int) * 21955340650000000000 ≤ (9844184747905552467223 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9844184747905552467223 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G007082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082F03AtanPositive.lo = N3.frac (513966388951928389633412811220002442185754281281713961363478348582075091208341112865876060967323778339710537050324983939643019206821785374790039946708114735915398983278374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_628f69287dd52616
  have hBridge10 : q11EdgeS000G007082F03AtanPositive.hi = N3.frac (513966388952226400489664095282205834929397027126353065090131211870710228183686928780175789720339356922381389429090725011806797639542665078398224201443503611907121710653263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7abee4bdc748758f
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1724656605610 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (513966388951928389633412811220002442185754281281713961363478348582075091208341112865876060967323778339710537050324983939643019206821785374790039946708114735915398983278374923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 241094754730330577859896521664496564466436365655843524009479807030750895674727612969904796767515944218460487833420594631781795910938420379411475428776769528901416527748661248 rfl
  have hInt13 : (513966388951928389633412811220002442185754281281713961363478348582075091208341112865876060967323778339710537050324983939643019206821785374790039946708114735915398983278374923 : Int) * 1099511627776 < ((1724656605610 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 86571645120073223328423766987946110670449503153067261417797658915672097345380309973910539474307061912343269247748168476240851469304707465226710182919768071098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G007082F03AtanPositive.lo) = N3.frac (1724656605610) 1099511627776 := root129_rdn_cert (1724656605610 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1724656605612 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (513966388952226400489664095282205834929397027126353065090131211870710228183686928780175789720339356922381389429090725011806797639542665078398224201443503611907121710653263861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 241094756531695661194994225764516048782951438600730209160614318195531139097160166409518936644564822693778394789987338551295692107610382974614149011102294207319828135344603135 rfl
  have hInt17 : (513966388952226400489664095282205834929397027126353065090131211870710228183686928780175789720339356922381389429090725011806797639542665078398224201443503611907121710653263861 : Int) * 1099511627776 ≤ (1724656605612 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 86571643318708139993326062887926626353934430208180576266663147750891853922947756534296399597258183437025362291181424556726955272632744870024036600594243392680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G007082F03AtanPositive.hi) = N3.frac (1724656605612) 1099511627776 := root129_rup_cert (1724656605612 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G007082F03AtanValue.lo = N3.frac (862328302805) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G007082F03AtanValue.hi = N3.frac (431164151403) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1724656605610 : Int) * 549755813888 = (862328302805 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G007082F03AtanPositive.lo) = q11EdgeS000G007082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1724656605612 : Int) * 274877906944 = (431164151403 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G007082F03AtanPositive.hi) = q11EdgeS000G007082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G007082F03 : EV := ⟨⟨((5062271198089 : Rat) / 1099511627776), ((316391949881 : Rat) / 68719476736)⟩, ⟨((1952759778769 : Rat) / 1099511627776), ((976379889385 : Rat) / 549755813888)⟩, ⟨((862328302805 : Rat) / 549755813888), ((431164151403 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G007082F03AtU_exact : edge q11EdgeS000G007082F03U q11EdgeS000G007082Y = q11EdgeS000G007082F03 := by
  refine q11Edge082_exact q11EdgeS000G007082F03U q11EdgeS000G007082Y q11EdgeS000G007082F03LogArgument q11EdgeS000G007082F03AtanArgument q11EdgeS000G007082F03LogValue q11EdgeS000G007082F03AtanValue q11EdgeS000G007082F03
    q11EdgeS000G007082F03LogArgument_exact q11EdgeS000G007082F03AtanArgument_exact q11EdgeS000G007082F03LogValue_exact q11EdgeS000G007082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F03U = N3.frac (29532554243716657401669) (5000165455763525405000) := rfl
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
  have hInt18 : (0 : Int) * 5000165455763525405000 ≤ (29532554243716657401669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29532554243716657401669 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G007082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000033091152705081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000033091152705080 rfl
  have hInt22 : (0 : Int) * 1000033091152705081 ≤ (13173204390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13173204390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G007082F03LogValue.lo = N3.frac (1952759778769) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G007082F03LogValue.hi = N3.frac (976379889385) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1952759778769 : Int) * (1099511627776 : Int) = (1952759778769 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F03LogValue.lo) = N3.frac (1952759778769) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (976379889385 : Int) * (549755813888 : Int) = (976379889385 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F03LogValue.hi) = N3.frac (976379889385) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G007082F03AtanValue.lo = N3.frac (862328302805) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G007082F03AtanValue.hi = N3.frac (431164151403) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1952759778769 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (853248150993 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F03LogValue.lo) - (1 : Rat)) = N3.frac (853248150993) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5497740059415878738979879649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29532554243716657401669 : Int) * (853248150993 : Int) * (5497740059415878738979879649280000 : Int) = (25198597302551713416168521962207317 : Int) * 5000165455763525405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F03LogValue.lo) - (1 : Rat))) = N3.frac (25198597302551713416168521962207317) (5497740059415878738979879649280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295109421418655264828030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13173204390000000 : Int) * (862328302805 : Int) * (4295109421418655264828030976 : Int) = (88747085813531838390234375 : Int) * 1000033091152705081 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G007082Y * q11EdgeS000G007082F03AtanValue.lo) = N3.frac (88747085813531838390234375) (4295109421418655264828030976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5497740059415878738979879649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295109421418655264828030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5497740059415878738979879649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((25198597302551713416168521962207317 : Int) * 4295109421418655264828030976 + (88747085813531838390234375 : Int) * 5497740059415878738979879649280000) * (5497740059415878738979879649280000 : Int) = (25312193572393034169308021962207317 : Int) * 5497740059415878738979879649280000 * 4295109421418655264828030976 := rfl
  have hBridge57 : ((q11EdgeS000G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F03AtanValue.lo)) = N3.frac (25312193572393034169308021962207317) (5497740059415878738979879649280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((976379889385 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (426624075497 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F03LogValue.hi) - (1 : Rat)) = N3.frac (426624075497) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748870029707939369489939824640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29532554243716657401669 : Int) * (426624075497 : Int) * (2748870029707939369489939824640000 : Int) = (12599298651290622985206119309804493 : Int) * 5000165455763525405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F03LogValue.hi) - (1 : Rat))) = N3.frac (12599298651290622985206119309804493) (2748870029707939369489939824640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147554710709327632414015488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13173204390000000 : Int) * (431164151403 : Int) * (2147554710709327632414015488 : Int) = (44373542906817377024765625 : Int) * 1000033091152705081 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G007082Y * q11EdgeS000G007082F03AtanValue.hi) = N3.frac (44373542906817377024765625) (2147554710709327632414015488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748870029707939369489939824640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147554710709327632414015488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748870029707939369489939824640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12599298651290622985206119309804493 : Int) * 2147554710709327632414015488 + (44373542906817377024765625 : Int) * 2748870029707939369489939824640000) * (2748870029707939369489939824640000 : Int) = (12656096786211349227797819309804493 : Int) * 2748870029707939369489939824640000 * 2147554710709327632414015488 := rfl
  have hBridge77 : ((q11EdgeS000G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F03AtanValue.hi)) = N3.frac (12656096786211349227797819309804493) (2748870029707939369489939824640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497740059415878738979879649280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5062271198089 : Int) * 5497740059415878738979879649280000 ≤ (25312193572393034169308021962207317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1958985653033349375629942421716992 rfl
  have hInt80 : (25312193572393034169308021962207317 : Int) * 1099511627776 < ((5062271198089 : Int)+1) * 5497740059415878738979879649280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3538754406382529363349937227563007 rfl
  have hBridge81 : (rdn ((q11EdgeS000G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F03AtanValue.lo))) = N3.frac (5062271198089) 1099511627776 := root129_rdn_cert (5062271198089 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748870029707939369489939824640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5062271198096 : Int)-1) * 2748870029707939369489939824640000 < (12656096786211349227797819309804493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794386499724372016475932687597567 rfl
  have hInt84 : (12656096786211349227797819309804493 : Int) * 1099511627776 ≤ (5062271198096 : Int) * 2748870029707939369489939824640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1954483529983567353014007137042432 rfl
  have hBridge85 : (rup ((q11EdgeS000G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F03AtanValue.hi))) = N3.frac (5062271198096) 1099511627776 := root129_rup_cert (5062271198096 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G007082F03.g.lo = N3.frac (5062271198089) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5062271198089 : Int) * 1099511627776 = (5062271198089 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F03AtanValue.lo))) = q11EdgeS000G007082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G007082F03.g.hi = N3.frac (316391949881) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5062271198096 : Int) * 68719476736 = (316391949881 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F03AtanValue.hi))) = q11EdgeS000G007082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G007082F03.l.lo = N3.frac (1952759778769) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1952759778769 : Int) * 1099511627776 = (1952759778769 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F03LogValue.lo) = q11EdgeS000G007082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G007082F03.l.hi = N3.frac (976379889385) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (976379889385 : Int) * 549755813888 = (976379889385 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F03LogValue.hi) = q11EdgeS000G007082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G007082F03.a.lo = N3.frac (862328302805) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (862328302805 : Int) * 549755813888 = (862328302805 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G007082F03AtanValue.lo = q11EdgeS000G007082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G007082F03.a.hi = N3.frac (431164151403) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (431164151403 : Int) * 274877906944 = (431164151403 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G007082F03AtanValue.hi = q11EdgeS000G007082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G007082F03_exact : edge (q11EdgeS000G007082X + frequencyEdge 3) q11EdgeS000G007082Y = q11EdgeS000G007082F03 := by
  rw [q11EdgeS000G007082F03U_exact]
  exact q11EdgeS000G007082F03AtU_exact

end Li2Lean.P0.Q11Data
end
